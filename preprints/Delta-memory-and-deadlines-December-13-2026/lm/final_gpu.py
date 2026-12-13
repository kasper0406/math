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
@torch.no_grad()
def diagnostic(net,rows):
    # Work in float64 to resolve small interventions in the last mixer.
    # This runs after all train/dev/test losses are computed.
    import copy
    f=copy.deepcopy(net).double()
    h=f.embed(rows[:,:-1])
    for block in f.blocks[:-1]:h=block(h)
    block=f.blocks[-1]
    m=block.mix
    q,k,v,a,b,g=m.project(block.norm(h))
    cut=96
    ix=slice(cut,cut+16)
    n=len(rows)
    out={}
    if a is None:
        mask=torch.ones(T,T,device=h.device,dtype=torch.bool).triu(1)
        P=(q@k.transpose(-1,-2)/math.sqrt(D)).masked_fill(mask,float('-inf')).softmax(-1)
        y=P@v
    else:
        r,l=transfer(q,k,a,b)
        I=torch.eye(T,device=h.device,dtype=h.dtype)
        P=r@solve(l,b,I)
        y=r@solve(l,b,v)
        M=I.new_zeros(n,H,D,4)
        limit=I.new_zeros(n,H,4)
        for t in range(cut-4,cut):
            M=M*a[:,:,t,None,None]
            limit=limit*a[:,:,t,None]
            kt=k[:,:,t,:,None]
            weights=b[:,:,t,None,None]
            M=M+weights*kt@(I[t-cut+4,:4]-kt.transpose(-1,-2)@M)
            limit[:,:,t-cut+4]=b[:,:,t]
        sv=torch.linalg.svdvals(M)
        ratio=(sv.sum(-1)/limit.sum(-1)).mean(1)
        assert ratio.max()<1.00001
        out['retention']=ratio
    C=P[:,:,ix,:cut]
    base=y[:,:,ix]
    removed=C@v[:,:,:cut]
    intervention=P[:,:,ix,cut:]@v[:,:,cut:]
    assert torch.allclose(base-removed,intervention,atol=2e-8,rtol=1e-8)
    def tail(x):
        hidden=h[:,ix]+m.output(x,None if g is None else g[:,ix])
        return f.head(hidden+block.ff(hidden))
    labels=rows[:,cut+1:cut+17,None]
    def nll(z):return -F.log_softmax(z,-1).gather(-1,labels).mean((1,2))
    factual,vary=torch.func.jvp(tail,(base,),(-removed,))
    target=nll(tail(intervention))-nll(factual)
    out.update(actual=target,logit=nll(factual+vary)-nll(factual),
        slope=((factual.softmax(-1)*vary).sum(-1)-vary.gather(2,labels).squeeze(2)).mean(1),
        gain=C.flatten(1).norm(dim=1),magnitude=removed.flatten(1).norm(dim=1))
    assert all(t.isfinite().all() for t in out.values())
    return {k:x.tolist() for k,x in out.items()}



def extended_rates(records):
    assert len(records)==60
    chosen={}
    for k in ['phase','selective','rope','dense','fixed','attention']:
        scores={}
        for rate in [.0015,.003,.006,.009,.012]:
            g=[r for r in records if r['kind']==k and r['peak']==rate]
            assert sorted(x['seed'] for x in g)==[610,611]
            scores[rate]=statistics.mean(r['val'] for r in g)
        print(k,scores)
        chosen[k]=min(scores,key=scores.get)
    return chosen

def final_runs(rates):
    settings()
    tr=read('train')
    dev=read('validation',256)
    test=read('test',512)
    records=[]
    for seed in range(620,628):
        trials=[(k,seed,r) for k in TYPES for r in sorted(set([.006,rates[k]]))]
        random.Random(seed+877).shuffle(trials)
        for args in trials:
            result=fit(*args,tr,dev,test,diagnostic)
            print('RECORD',json.dumps(result,allow_nan=False),flush=True)
            with open('phase_test.jsonl','a') as f:f.write(json.dumps(result,allow_nan=False)+'\n')
            records.append(result)
    return records
heldout=final_runs({'phase': 0.006, 'selective': 0.009, 'rope': 0.009, 'dense': 0.009, 'fixed': 0.009, 'attention': 0.006})
