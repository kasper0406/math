"""Reproducible direct-write associative recall. Run with ../../real/.venv/bin/python."""
from pathlib import Path
import math,torch,sys,csv,hashlib,random,time,statistics,multiprocessing as mp,json
import torch.nn.functional as F
from torch import nn
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
ROOT=Path(__file__).resolve().parent
MODES=['dense','rope','phase','fixed','selective','hybrid','attention']
LR=(.003,.01,.03)
NSTEP=480
B=16

def batch(seed,n,t=64):
    g=torch.Generator().manual_seed(seed)
    ids=torch.rand(n,128,generator=g).argsort(1)[:,:t].contiguous()
    value=(2*torch.randint(2,(n,t),generator=g)-1).float()
    return ids,value

def inputs(seed):
    return batch(23000+seed,NSTEP*B)

def evaluation():
    return dict(dev=batch(43001,256),probe=batch(43002,128),test=batch(43003,1024),long=batch(43004,1024,128))

def unit(x):
    return F.normalize(x,dim=-1,eps=1e-8)

def rotate(x,theta,half=False):
    a,b=x.chunk(2,-1) if half else (x[...,::2],x[...,1::2])
    c,s=theta.cos(),theta.sin()
    pair=(a*c-b*s,b*c+a*s)
    return torch.cat(pair,-1) if half else torch.stack(pair,-1).flatten(-2)

def phase(q,k,pos,scale):
    d=q.size(-1)
    j=torch.arange(d//2,dtype=q.dtype)
    omega=(2*j+1)*(math.pi/d)
    u,v=k[...,::2],k[...,1::2]
    phi=scale*torch.tanh(2*(u+v*torch.sigmoid(u)))
    k=torch.stack((torch.cos(phi),torch.sin(phi)),-1).flatten(-2)
    return rotate(unit(q),len(pos)*omega),rotate(unit(k),pos[:,None]*omega)

class Recall(nn.Module):
    def __init__(self,mode):
        super().__init__()
        self.mode=mode
        self.symbols=nn.Embedding(128,48)
        self.norm=nn.LayerNorm(48)
        self.qk=nn.Linear(48,32,bias=False)
        self.gates=nn.Linear(48,2)
        with torch.no_grad():self.gates.bias.copy_(torch.tensor([4.5,-1.]))
        self.scale=nn.Parameter(torch.tensor(math.log(2.)))
        if mode=='attention':
            self.temp=nn.Parameter(torch.tensor(math.log(4.)))
        if mode=='selective':
            self.phi=nn.Sequential(nn.Linear(48,32,bias=False),nn.Linear(32,8,bias=False))
            self.filt=nn.Conv1d(8,8,4,groups=8,bias=False)

    def project(self,ids):
        x=self.norm(self.symbols(ids))
        t=ids.size(1)
        pos=torch.arange(t,dtype=x.dtype)
        q,k=F.silu(self.qk(x)).chunk(2,-1)
        mode=self.mode
        if mode in ('dense','attention'):
            q,k=unit(q),unit(k)
        elif mode=='rope':
            om=10000.**(-torch.arange(8,dtype=x.dtype)/8)
            q,k=rotate(unit(q),t*om),rotate(unit(k),pos[:,None]*om)
        elif mode=='selective':
            # Query at common step t. All counterfactual queries follow the same write prefix.
            raw=self.phi(unit(x))
            inc=self.filt(F.pad(raw.transpose(1,2),(3,0))).transpose(1,2)
            hist=(raw[:,-3:]*self.filt.weight[:,0,:3].T).sum(1,keepdim=True)
            nxt=hist+raw*self.filt.weight[:,0,-1]
            om=500000.**(-torch.arange(8,dtype=x.dtype)/8)
            a=inc.cumsum(1)
            q=rotate(unit(q),(a[:,-1:]+nxt)*om,True)
            k=rotate(unit(k),a*om,True)
        elif mode=='hybrid':
            q2,k2=phase(q[...,8:],k[...,8:],pos,1.)
            q=torch.cat((unit(q[...,:8]),q2),-1)/math.sqrt(2)
            k=torch.cat((unit(k[...,:8]),k2),-1)/math.sqrt(2)
        else:
            assert mode in ('phase','fixed')
            q,k=phase(q,k,pos,float(mode=='phase'))
        a,beta=self.gates(x).sigmoid().unbind(-1)
        return q,k,a.clamp_min(1e-6),beta

    def response(self,ids):
        q,k,a,beta=self.project(ids)
        sim=q@k.transpose(1,2)
        if self.mode=='attention':
            return (self.temp.exp()*sim).softmax(-1),None
        z=a.log().cumsum(1)
        decay=(z[:,:,None]-z[:,None,:]).tril().exp().tril()
        L=((k@k.transpose(1,2))*decay*beta[:,:,None]).tril(-1)
        R=sim*decay[:,-1:, :]
        A=torch.linalg.solve_triangular(L.transpose(1,2),R.transpose(1,2),
                 upper=True,unitriangular=True).transpose(1,2)*beta[:,None,:]
        return A,(k,a,beta)

    def forward(self,ids,val):
        A,_=self.response(ids)
        return self.scale.exp()*(A@val[...,None]).squeeze(-1)

def acc(z):
    return (z>0).float()+.5*(z==0).float()

@torch.no_grad()
def retention(info):
    k,a,beta=info
    b,t,d=k.shape
    k=k.reshape(-1,4,d)
    a=a.reshape(-1,4)
    beta=beta.reshape(-1,4)
    M=k.new_zeros(len(k),d,4)
    bnd=beta.clone()
    I=torch.eye(4,dtype=M.dtype)
    for j in range(4):
        M=M*a[:,j,None,None]
        r=I[j]-(k[:,j,:,None]*M).sum(1)
        M=M+beta[:,j,None,None]*k[:,j,:,None]*r[:,None,:]
        bnd[:,:j]*=a[:,j,None]
    s=torch.linalg.svdvals(M.double())
    assert torch.all(s.sum(1)<=bnd.sum(1)+2e-5)
    mass=s.sum(1).reshape(b,-1).repeat_interleave(4,1)
    rat=mass/bnd.sum(1).reshape(b,-1).repeat_interleave(4,1)
    if torch.allclose(rat,torch.ones_like(rat),atol=1e-6,rtol=0): rat=torch.ones_like(rat)
    return mass,rat

@torch.no_grad()
def diagnostics(m,pair):
    ids,val=pair
    A,info=m.response(ids)
    rho=A.diagonal(dim1=1,dim2=2)/A.norm(dim=2).clamp_min(1e-15)
    noise=(2*torch.randint(2,(*ids.shape,128),generator=torch.Generator().manual_seed(93812))-1).float()
    sc=dict(target=A.diagonal(dim1=1,dim2=2),rho=rho,gaussian=.5+rho.clamp(-1,1).asin()/math.pi,
            mc=acc((A@noise)*noise).mean(2),early=acc((A@val[...,None]).squeeze(-1)*val))
    if info is not None:sc['mass'],sc['retention']=retention(info)
    return {k:x.double().mean(0).flip(0).tolist() for k,x in sc.items()}

@torch.no_grad()
def metrics(m,pair):
    ids,val=pair
    z=torch.cat([m(i,v)*v for i,v in zip(ids.split(32),val.split(32))])
    return dict(acc=acc(z).mean(0).flip(0).tolist(),ce=F.softplus(-z).double().mean(0).flip(0).tolist())

def fit(job):
    mode,seed,lr,stage=job
    torch.manual_seed(seed)
    m=Recall(mode)
    data=inputs(seed)
    evaldata=evaluation()
    opt=torch.optim.AdamW(m.parameters(),lr=lr,weight_decay=.01)
    result=dict(mode=mode,seed=seed,peak=lr,params=sum(x.numel() for x in m.parameters()),
                train_seconds=0.,failed=0)
    for step,(ix,v) in enumerate(zip(data[0].split(B),data[1].split(B)),1):
        tic=time.perf_counter()
        ratio=step/24 if step<=24 else .55+.45*math.cos(math.pi*(step-24)/(NSTEP-24))
        opt.param_groups[0]['lr']=lr*ratio
        opt.zero_grad(set_to_none=True)
        loss=F.softplus(-m(ix,v)*v).mean()
        loss.backward()
        norm=nn.utils.clip_grad_norm_(m.parameters(),1.)
        if not torch.isfinite(norm):
            result['failed']=step
            return result
        opt.step()
        result['train_seconds']+=time.perf_counter()-tic
        if step==48 and stage=='test':
            result['diag']=diagnostics(m,evaldata['probe'])
    for key in (('dev',) if stage=='dev' else ('test','long')):
        result[key]=metrics(m,evaldata[key])
    return result

def load(stage):
    return [json.loads(s) for s in (ROOT/f'{stage}.jsonl').read_text().splitlines()]

def choices():
    rows=load('dev')
    assert len(rows)==len(MODES)*6
    best={}
    for mode in MODES:
        losses={lr:statistics.mean(statistics.mean(r['dev']['ce']) if not r['failed'] else float('inf')
                   for r in rows if r['peak']==lr and r['mode']==mode) for lr in LR}
        best[mode]=min(losses,key=losses.get)
        print(mode,losses,best[mode],flush=True)
    return best

def run(stage):
    assert stage in ('dev','test')
    jobs=[]
    if stage=='test':peaks=choices()
    for seed in ([501,502] if stage=='dev' else range(511,521)):
        for mode in MODES:
            for lr in (LR if stage=='dev' else [peaks[mode]]):
                jobs.append((mode,seed,lr,stage))
    random.Random(99221).shuffle(jobs)
    with (ROOT/f'{stage}.jsonl').open('w') as f,mp.get_context('spawn').Pool(3) as pool:
        for i,row in enumerate(pool.imap(fit,jobs)):
            print(stage,i+1,len(jobs),row['mode'],row['seed'],round(row['train_seconds'],3),row['failed'],flush=True)
            f.write(json.dumps(row,allow_nan=False)+'\n')
            f.flush()
    if stage=='dev':choices()
if __name__=='__main__':run(sys.argv[1])
