import os, math, sys, json, time, hashlib, random, statistics, pathlib
import torch
from torch import nn
import torch.nn.functional as F

D,H,T,W,B,STEPS=32,4,192,128,16,512
TYPES=('phase','selective','rope','fixed','dense','attention')
RATES=(.0015,.003,.006)

def turn(x,angle,split=False):
    a,b=x.chunk(2,-1) if split else (x[...,::2],x[...,1::2])
    c,s=angle.cos(),angle.sin()
    two=a*c-b*s,b*c+a*s
    return torch.cat(two,-1) if split else torch.stack(two,-1).flatten(-2)

def unit(x):
    return F.normalize(x,dim=-1,eps=1e-8)

def transfer(q,k,a,b):
    # q, k are unit norm. Output scaling is subsumed by within-head RMS.
    z=a.log().cumsum(-1)
    g=(z.unsqueeze(-1)-z.unsqueeze(-2)).tril().exp().tril()
    l=((k@k.transpose(-1,-2))*g*b.unsqueeze(-1)).tril(-1)
    return (q@k.transpose(-1,-2))*g,l

def solve(l,b,v):
    return torch.linalg.solve_triangular(l,b.unsqueeze(-1)*v,upper=False,unitriangular=True)

def rms(x):
    return F.rms_norm(x,(D,),eps=1e-5)

class Mixer(nn.Module):
    def __init__(self,kind):
        super().__init__()
        self.kind=kind
        self.qkv=nn.Linear(W,3*W,bias=False)
        self.out=nn.Linear(W,W,bias=False)
        if kind!='attention':
            self.filt=nn.Conv1d(3*W,3*W,4,groups=3*W,bias=False)
            self.gate=nn.Linear(W,W+2*H)
            with torch.no_grad():
                self.gate.bias[:H].fill_(2.5)
                self.gate.bias[H:2*H].zero_()
        j=torch.arange(D//2)
        f=(2*j+1)*(math.pi/D) if kind in ('phase','fixed') else (500000. if kind=='selective' else 10000.)**(-2*j/D)
        self.register_buffer('freq',f)
        self.register_buffer('theta',torch.arange(T)[:,None]*f)
        if kind=='selective':
            with torch.random.fork_rng(devices=[]):
                self.addr=nn.Sequential(nn.Linear(W,32,bias=False),nn.Linear(32,W//2,bias=False))
                self.conv=nn.Conv1d(W//2,W//2,4,groups=W//2,bias=False)

    def project(self,x):
        n,t,_=x.shape
        y=self.qkv(x)
        if self.kind!='attention':
            y=F.silu(self.filt(F.pad(y.transpose(1,2),(3,0))).transpose(1,2))
        q,k,v=y.reshape(n,t,3,H,D).permute(2,0,3,1,4).unbind()
        th=self.theta[:t]
        if self.kind=='attention':return turn(q,th),turn(k,th),v,None,None,None
        if self.kind in ('phase','fixed'):
            u,w=k[...,::2],k[...,1::2]
            phi=(1. if self.kind=='phase' else 0.)*torch.tanh(2*(u+w*u.sigmoid()))
            k=unit(torch.stack((phi.cos(),phi.sin()),-1).flatten(-2))
        if self.kind=='selective':
            delta=self.conv(F.pad(self.addr(unit(x)).transpose(1,2),(3,0))).transpose(1,2)
            th=delta.reshape(n,t,H,D//2).transpose(1,2).cumsum(-2)*self.freq
        q,k=unit(q),unit(k)
        if self.kind!='dense':
            q,k=turn(q,th,self.kind=='selective'),turn(k,th,self.kind=='selective')
        a,b,gate=self.gate(x).split((H,H,W),-1)
        return q,k,v,a.transpose(1,2).sigmoid().clamp_min(1e-6),b.transpose(1,2).sigmoid(),F.silu(gate)

    def output(self,y,g):
        if g is not None:y=rms(y)
        y=y.transpose(1,2).flatten(2)
        return self.out(y if g is None else y*g)

    def forward(self,x):
        q,k,v,a,b,g=self.project(x)
        if self.kind=='attention':
            y=F.scaled_dot_product_attention(q,k,v,is_causal=True)
        else:
            r,l=transfer(q,k,a,b)
            y=r@solve(l,b,v)
        return self.output(y,g)

class Block(nn.Module):
    def __init__(self,kind):
        super().__init__()
        self.norm=nn.LayerNorm(W)
        self.ff=nn.Sequential(nn.LayerNorm(W),nn.Linear(W,W*2),nn.GELU(),nn.Linear(W*2,W))
        # Same non-mixer weights even when parameter counts differ.
        seed=int(torch.randint(2**30,()))
        with torch.random.fork_rng(devices=[]):
            torch.random.default_generator.manual_seed(seed)
            self.mix=Mixer(kind)
    def forward(self,x):
        x=x+self.mix(self.norm(x))
        return x+self.ff(x)

class LM(nn.Module):
    def __init__(self,kind):
        super().__init__()
        self.embed=nn.Embedding(256,W)
        self.head=nn.Sequential(nn.LayerNorm(W),nn.Linear(W,256,bias=False))
        self.blocks=nn.ModuleList(Block(kind) for _ in range(3))
    def forward(self,x):
        h=self.embed(x)
        for block in self.blocks:h=block(h)
        return self.head(h)
# concatenate after model.py
def read(part,windows=0):
    raw=bytearray(pathlib.Path(f'wiki_{part}.txt').read_bytes())
    y=torch.frombuffer(raw,dtype=torch.uint8).to('cuda')
    if not windows:return y
    start=torch.linspace(0,len(y)-T-1,windows,dtype=torch.double).round().long()
    assert (start.diff()>T).all()
    return y[start.cuda()[:,None]+torch.arange(T+1,device='cuda')].long()

@torch.no_grad()
def score(net,rows):
    return float(torch.stack([ce(net,r) for r in rows.split(32)]).mean())

def ce(net,r):
    return F.cross_entropy(net(r[:,:-1]).flatten(0,1),r[:,1:].flatten())

def fit(kind,seed,peak,tr,dev,test,diag=None,graph=True):
    torch.cuda.synchronize()
    start=time.perf_counter()
    torch.manual_seed(seed)
    net=LM(kind).cuda()
    raw=torch.randint(len(tr)-T,(STEPS,B),generator=torch.Generator().manual_seed(seed+60000))
    batches=tr[raw.cuda()[:,:,None]+torch.arange(T+1,device='cuda')].long()
    sched=[peak*(t/32 if t<=32 else .55+.45*math.cos(math.pi*(t-32)/(STEPS-32))) for t in range(1,STEPS+1)]
    lrs=torch.tensor(sched,device='cuda')
    lr=lrs[0].clone()
    opt=torch.optim.AdamW(net.parameters(),lr=lr,weight_decay=.01,capturable=True,fused=True)
    data=batches[0].clone()
    def step():
        opt.zero_grad(set_to_none=True)
        objective=ce(net,data)
        objective.backward()
        norm=nn.utils.clip_grad_norm_(net.parameters(),1.)
        opt.step()
        return torch.stack([objective.detach(),norm.detach()])
    log=torch.empty((STEPS,2),device='cuda')
    # Capture is a recording operation, replay performs step 5.
    ticks={}
    stream=torch.cuda.Stream()
    stream.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(stream):
        for j in range(STEPS):
            lr.copy_(lrs[j])
            data.copy_(batches[j])
            if not graph or j<4:
                sample=step()
            else:
                if j==4:
                    cg=torch.cuda.CUDAGraph()
                    with torch.cuda.graph(cg,stream=stream):sample=step()
                cg.replay()
            log[j].copy_(sample)
            if j+1 in (64,256):
                ticks['dev'+str(j+1)]=score(net,dev[:64])
    torch.cuda.current_stream().wait_stream(stream)
    torch.cuda.synchronize()
    seconds=time.perf_counter()-start
    assert int(next(iter(opt.state.values()))['step'])==STEPS
    finite=bool(log.isfinite().all())
    rec=dict(kind=kind,seed=seed,peak=peak,params=sum(p.numel() for p in net.parameters()),**ticks,
             sec=seconds,failed=not finite,first=float(log[0,0]),last=float(log[-1,0]),val=score(net,dev) if finite else 1e6)
    if test is not None and finite:
        rec['test']=score(net,test)
        if diag is not None:rec['diagnostics']=diag(net,dev[:64])
    return rec

def settings():
    torch.set_float32_matmul_precision('high')
    torch.backends.cudnn.allow_tf32=True
    print('GPU',torch.cuda.get_device_name(),torch.__version__,torch.version.cuda,flush=True)

def jobs(stage,chosen=None,diag=None):
    settings()
    tr=read('train')
    dev=read('validation',256)
    test=None if stage=='dev' else read('test',512)
    records=[]
    for seed in (range(610,612) if stage=='dev' else range(620,628)):
        trials=[(k,seed,r) for k in TYPES for r in (RATES if stage=='dev' else [chosen[k]])]
        random.Random(seed+877).shuffle(trials)
        for args in trials:
            result=fit(*args,tr,dev,test,diag)
            print('RECORD',json.dumps(result,allow_nan=False),flush=True)
            with open('phase_'+stage+'.jsonl','a') as f:f.write(json.dumps(result,allow_nan=False)+'\n')
            records.append(result)
    return records
# concatenate after model.py and train.py
class Alternate(Mixer):
    def project(self,x):
        if self.kind not in ['cyclic','signed15','gatedattn']:
            return super().project(x)
        n,t,_=x.shape
        y=self.qkv(x)
        y=F.silu(self.filt(F.pad(y.transpose(1,2),(3,0))).transpose(1,2))
        q,k,v=y.reshape(n,t,3,H,D).permute(2,0,3,1,4).unbind()
        timing=self.theta[:t]
        a,b,gate=self.gate(x).split((H,H,W),-1)
        if self.kind=='gatedattn':
            return turn(q,timing),turn(k,timing),v,None,None,F.silu(gate)
        q=unit(q)
        u,w=k[...,::2],k[...,1::2]
        phi=torch.tanh(2*(u+w*u.sigmoid()))
        phi=torch.cat((phi[...,:1]*0,phi[...,1:]),-1)
        k=torch.stack((phi.cos(),phi.sin()),-1).flatten(-2)
        if self.kind=='signed15':
            k,q=turn(unit(k),timing),turn(q,timing)
        else:
            ang=timing[:,1:]
            parity=self.parity[:t,None]
            q=torch.cat((q[...,:1],q[...,1:2]*parity,turn(q[...,2:],ang)),-1)
            f=k[...,:1]
            k=torch.cat((f,f*parity,math.sqrt(2.)*turn(k[...,2:],ang)),-1)/math.sqrt(D)
        return q,k,v,a.transpose(1,2).sigmoid().clamp_min(1e-6),b.transpose(1,2).sigmoid(),F.silu(gate)

    def forward(self,x):
        if self.kind=='gatedattn':
            q,k,v,_,_,g=self.project(x)
            return self.output(F.scaled_dot_product_attention(q,k,v,is_causal=True),g)
        return super().forward(x)

Original=LM
class LM(Original):
    def __init__(self,kind):
        super().__init__('phase' if kind=='signed15' else kind)
        for block in self.blocks:
            m=block.mix
            m.__class__=Alternate
            m.kind=kind
            if kind=='cyclic':
                m.register_buffer('parity',1.-2*(torch.arange(T)%2))
                m.theta.copy_(torch.arange(T)[:,None]*(2*math.pi/D)*torch.arange(D//2)[None,:])

def clock_check():
    for knd in ('cyclic','signed15','phase','gatedattn'):
        m=LM(knd).blocks[0].mix
        x=torch.ones(2,2*D+4,W)
        q,k,v,a,b,g=m.project(x)
        if a is not None:
            r=k[0,0,4:D+4]
            assert (r@r.T-torch.eye(D)).abs().max()<1e-5
            assert (k[:,:,4:D+4]*(1 if knd=='cyclic' else -1)-k[:,:,4+D:4+2*D]).abs().max()<1e-5
        assert torch.allclose(m(x[:,:32]),m(x)[:,:32],rtol=1e-4,atol=2e-5)
    print('clock and causal tests passed',flush=True)

def replicate():
    settings()
    tr=read('train')
    dev=read('validation',256)
    test=read('test',512)
    records=[]
    for seed in range(710,718):
        variants=['phase','selective','cyclic','signed15','gatedattn']
        random.Random(seed+877).shuffle(variants)
        for k in variants:
            row=fit(k,seed,.006,tr,dev,test)
            print('RECORD',json.dumps(row,allow_nan=False),flush=True)
            records.append(row)
    return records
clock_check()
replication=replicate()
