"""Intervene on the sign of a Fourier clock, keeping its repeated-content guarantee."""
from recall import *
from check import check_probability
ARMS=['dense','phase','phase14','fixed','cyclic','cycle0']
TASKS={'fixed24':[24],'gap16':[16,32],'gap32':[8,40],'all':list(range(1,65))}

def modified(q,k,pos,mode):
    if mode=='phase14':
        return phase(q,torch.cat([k[...,:2]*0,k[...,2:]],-1),pos,1.)
    assert mode in ('cyclic','cycle0')
    j=torch.arange(1,8,dtype=q.dtype)
    omega=j*math.pi/8
    u,v=k[...,2::2],k[...,3::2]
    phi=float(mode=='cyclic')*torch.tanh(2*(u+v*torch.sigmoid(u)))
    p=torch.stack([phi.cos(),phi.sin()],-1).flatten(-2)*math.sqrt(2.)
    w=(1-2*pos.remainder(2))
    fixed=torch.stack((torch.ones_like(w),w),dim=-1).expand(len(q),-1,-1)
    k=torch.cat([fixed,rotate(p,pos[:,None]*omega)],-1)/4.
    q=unit(q)
    q=torch.cat([q[...,0:1],q[...,1:2]*((-1)**len(pos)),rotate(q[...,2:],len(pos)*omega)],-1)
    return q,k

class Variant(Recall):
    def project(self,ids):
        if self.mode not in ('cyclic','cycle0','phase14'):return super().project(ids)
        x=self.norm(self.symbols(ids))
        t=ids.size(1)
        pos=torch.arange(t,dtype=x.dtype)
        q,k=F.silu(self.qk(x)).chunk(2,-1)
        q,k=modified(q,k,pos,self.mode)
        a,beta=self.gates(x).sigmoid().unbind(-1)
        return q,k,a.clamp_min(1e-6),beta

def new_data():
    return dict(dev=batch(44001,256),probe=batch(44002,128),test=batch(44003,2048))

def evaluate(m,pair,lags):
    scores=metrics(m,pair)
    return {k:statistics.mean(vals[i-1] for i in lags) for k,vals in scores.items()}

def train(job):
    mode,task,seed,lr,stage=job
    torch.manual_seed(seed)
    m=Variant(mode)
    data=inputs(seed)
    evaldata=new_data()
    lags=TASKS[task]
    indices=[64-j for j in lags]
    opt=torch.optim.AdamW(m.parameters(),lr=lr,weight_decay=.01)
    result=dict(mode=mode,task=task,seed=seed,peak=lr,params=sum(x.numel() for x in m.parameters()),
                train_seconds=0.,failed=0)
    for step,(ix,v) in enumerate(zip(data[0].split(B),data[1].split(B)),1):
        tic=time.perf_counter()
        ratio=step/24 if step<=24 else .55+.45*math.cos(math.pi*(step-24)/(NSTEP-24))
        opt.param_groups[0]['lr']=lr*ratio
        opt.zero_grad(set_to_none=True)
        loss=F.softplus((-m(ix,v)*v)[:,indices]).mean()
        loss.backward()
        norm=nn.utils.clip_grad_norm_(m.parameters(),1.)
        if not torch.isfinite(norm):
            result['failed']=step
            return result
        opt.step()
        result['train_seconds']+=time.perf_counter()-tic
        if step==48 and stage=='test':
            result['diag']=diagnostics(m,evaldata['probe'])
    if stage=='test':result['test']=metrics(m,evaldata['test'])
    else:result['dev']=evaluate(m,evaldata['dev'],lags)
    return result

def choose():
    rows=load('clock_dev')
    assert len(rows)==len(ARMS)*len(TASKS)*6
    best={}
    for task in TASKS:
        for mode in ARMS:
            losses={lr:statistics.mean(r['dev']['ce'] if not r['failed'] else float('inf')
                   for r in rows if r['peak']==lr and r['mode']==mode and r['task']==task) for lr in LR}
            best[mode,task]=min(losses,key=losses.get)
            print(task,mode,losses,best[mode,task],flush=True)
    return best

def launch(stage):
    assert stage in ('dev','test')
    jobs=[]
    if stage=='test':peaks=choose()
    for seed in ([601,602] if stage=='dev' else range(611,621)):
        for mode in ARMS:
            for task in TASKS:
                for lr in (LR if stage=='dev' else [peaks[mode,task]]):
                    jobs.append((mode,task,seed,lr,stage))
    random.Random(190221).shuffle(jobs)
    with (ROOT/f'clock_{stage}.jsonl').open('w') as f,mp.get_context('spawn').Pool(3) as pool:
        for i,row in enumerate(pool.imap(train,jobs)):
            print(stage,i+1,len(jobs),row['task'],row['mode'],row['seed'],round(row['train_seconds'],3),row['failed'],flush=True)
            f.write(json.dumps(row,allow_nan=False)+'\n')
            f.flush()
    if stage=='dev':choose()

def checks():
    seen=set()
    for seed in [501,502,601,602,*range(511,521),*range(611,621)]:
        for ids in inputs(seed)[0].byte().numpy():
            h=ids.tobytes()
            assert h not in seen
            seen.add(h)
    for ids,v in [*evaluation().values(),*new_data().values()]:
        for row in ids.byte().numpy():
            h=row[:64].tobytes()
            assert h not in seen
            seen.add(h)
    print('Unique sequences after 64 writes',len(seen))
    for mode in ('cyclic','cycle0','phase','fixed','phase14'):
        torch.manual_seed(772)
        m=Variant(mode).double()
        for n in (33,64):
            q,k,_,_=m.project(torch.zeros(3,n,dtype=torch.long))
            assert torch.allclose(k[:,:16]@k[:,:16].transpose(1,2),torch.eye(16,dtype=k.dtype),rtol=0,atol=1e-10)
            sign=1 if mode in ('cyclic','cycle0') else -1
            assert torch.allclose(k[:,16:],sign*k[:,:-16],atol=1e-10)
            assert torch.allclose(q.norm(dim=-1),torch.ones_like(q[...,0]))
            assert torch.allclose(k.norm(dim=-1),torch.ones_like(k[...,0]))
            if mode in ('cyclic','phase14'):
                m.zero_grad()
                m(batch(600,2,n)[0],batch(600,2,n)[1].double()).mean().backward()
                grad=m.qk.weight.grad
                assert (grad[16:18]==0).all() and (grad[18:].norm(dim=-1)>0).all()
        print(mode,'Gram, period, normalization checks passed')
if __name__=='__main__':
    if sys.argv[1]=='check':checks()
    else:launch(sys.argv[1])
