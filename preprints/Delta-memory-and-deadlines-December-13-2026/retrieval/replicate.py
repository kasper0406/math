"""Fresh replication at twice the width and length."""
from clock_trial import *
D=32
NEW={'gap32':[32,64],'gap64':[16,80]}
class Wide(Recall):
    def __init__(self,mode):
        super().__init__(mode)
        self.qk=nn.Linear(48,2*D,bias=False)
    def project(self,ids):
        x=self.norm(self.symbols(ids))
        t=ids.size(1)
        pos=torch.arange(t,dtype=x.dtype)
        q,k=F.silu(self.qk(x)).chunk(2,-1)
        if self.mode=='dense':q,k=unit(q),unit(k)
        elif self.mode=='phase':q,k=phase(q,k,pos,1.)
        else:
            assert self.mode=='cyclic'
            j=torch.arange(1,D//2,dtype=q.dtype)
            omega=j*math.pi/(D//2)
            u,v=k[...,2::2],k[...,3::2]
            phi=torch.tanh(2*(u+v*torch.sigmoid(u)))
            p=torch.stack([phi.cos(),phi.sin()],-1).flatten(-2)*math.sqrt(2.)
            fixed=torch.stack((torch.ones_like(pos),1-2*pos.remainder(2)),dim=-1).expand(len(q),-1,-1)
            k=torch.cat([fixed,rotate(p,pos[:,None]*omega)],-1)/math.sqrt(D)
            q=unit(q)
            q=torch.cat([q[...,0:1],q[...,1:2]*((-1)**t),rotate(q[...,2:],t*omega)],-1)
        a,beta=self.gates(x).sigmoid().unbind(-1)
        return q,k,a.clamp_min(1e-6),beta

def wide_data(seed):
    return batch(23000+seed,NSTEP*B,128)
def testing():
    return batch(45001,1024,128)
def run_wide(job):
    mode,task,seed=job
    torch.manual_seed(seed)
    m=Wide(mode)
    data=wide_data(seed)
    indices=[128-j for j in NEW[task]]
    opt=torch.optim.AdamW(m.parameters(),lr=.03,weight_decay=.01)
    result=dict(mode=mode,task=task,seed=seed,params=sum(x.numel() for x in m.parameters()),
                train_seconds=0.,failed=0)
    for step,(ix,v) in enumerate(zip(data[0].split(B),data[1].split(B)),1):
        tic=time.perf_counter()
        ratio=step/24 if step<=24 else .55+.45*math.cos(math.pi*(step-24)/(NSTEP-24))
        opt.param_groups[0]['lr']=.03*ratio
        opt.zero_grad(set_to_none=True)
        loss=F.softplus((-m(ix,v)*v)[:,indices]).mean()
        loss.backward()
        norm=nn.utils.clip_grad_norm_(m.parameters(),1.)
        if not torch.isfinite(norm):
            result['failed']=step
            return result
        opt.step()
        result['train_seconds']+=time.perf_counter()-tic
    result['test']=metrics(m,testing())
    return result

def validate():
    seen=set()
    def add(pair):
        for row in pair[0].byte().numpy():
            h=row[:64].tobytes()
            assert h not in seen
            seen.add(h)
    for seed in [501,502,601,602,*range(511,521),*range(611,621)]:add(inputs(seed))
    for x in [*evaluation().values(),*new_data().values(),testing()]:add(x)
    for seed in range(711,719):add(wide_data(seed))
    print(len(seen),'unique sequences')
    for mode,s in [('phase',-1),('cyclic',1)]:
        m=Wide(mode).double()
        q,k,a,beta=m.project(torch.zeros(3,128,dtype=torch.long))
        assert torch.allclose(k[:,:D]@k[:,:D].transpose(1,2),torch.eye(D,dtype=k.dtype),rtol=0,atol=1e-10)
        assert torch.allclose(k[:,D:],s*k[:,:-D],atol=1e-10)
        ids,val=testing()
        ids,val=ids[:2],val[:2].double()
        q,k,a,beta=m.project(ids)
        state=torch.zeros_like(k[:,0])
        for t in range(ids.size(1)):
            state=state*a[:,t,None]
            state=state+beta[:,t,None]*k[:,t]*(val[:,t]-(state*k[:,t]).sum(1))[:,None]
        pred=m.scale.exp()*(q*state[:,None,:]).sum(2)
        assert torch.allclose(pred,m(ids,val),rtol=1e-10,atol=1e-10)
        print(mode,'Gram, period and sequential checks passed')
if __name__=='__main__':
    validate()
    jobs=[(m,t,i) for m in ['dense','phase','cyclic'] for t in NEW for i in range(711,719)]
    random.Random(7731).shuffle(jobs)
    with (ROOT/'wide.jsonl').open('w') as f,mp.get_context('spawn').Pool(3) as pool:
        for i,row in enumerate(pool.imap(run_wide,jobs)):
            print(i+1,len(jobs),row['task'],row['mode'],row['seed'],round(row['train_seconds'],3),row['failed'],flush=True)
            f.write(json.dumps(row,allow_nan=False)+'\n')
            f.flush()
