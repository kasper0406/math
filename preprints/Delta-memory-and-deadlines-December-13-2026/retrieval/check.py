from recall import *
from itertools import product

def check_data():
    rows={}
    for name,pair in list(evaluation().items())+[(str(i),inputs(i)) for i in [501,502,*range(511,521)]]:
        ids,val=pair
        assert val.abs().eq(1).all()
        assert ids.sort(1).values.diff(dim=1).gt(0).all()
        for row in ids.byte().numpy():
            prefix=row[:64].tobytes()
            assert prefix not in rows
            rows[prefix]=name
    print(len(rows),'unique address sequences, comparing first 64, at all splits/seeds')

def check():
    ids,val=batch(37,3,20)
    val=val.double().requires_grad_()
    baseline=None
    for mode in MODES:
        torch.manual_seed(710)
        m=Recall(mode).double()
        named=dict(m.named_parameters())
        if baseline is None:baseline=named
        assert all(torch.equal(x,named[k]) for k,x in baseline.items())
        actual=m(ids,val)
        q,k,a,beta=m.project(ids)
        if mode=='selective':
            x=m.norm(m.symbols(ids))
            q0,k0=F.silu(m.qk(x)).chunk(2,-1)
            for i in (0,10,19):
                full=torch.cat([x,x[:,i:i+1]],dim=1)
                raw=m.phi(unit(full))
                u=m.filt(F.pad(raw.transpose(1,2),(3,0))).transpose(1,2)
                angles=u.cumsum(1)*500000.**(-torch.arange(8,dtype=x.dtype)/8)
                assert torch.allclose(rotate(unit(q0[:,i]),angles[:,-1],True),q[:,i])
                assert torch.allclose(rotate(unit(k0),angles[:,:-1],True),k)
        if mode=='attention':
            ref=m.scale.exp()*((q@k.transpose(1,2)*m.temp.exp()).softmax(2)@val[...,None]).squeeze(-1)
        else:
            s=torch.zeros_like(k[:,0])
            for t in range(ids.size(1)):
                s=s*a[:,t,None]
                s=s+beta[:,t,None]*k[:,t]*(val[:,t]-(s*k[:,t]).sum(1))[:,None]
            ref=m.scale.exp()*(q*s[:,None,:]).sum(2)
        assert torch.allclose(actual,ref,rtol=1e-10,atol=1e-10)
        variables=[*m.parameters(),val]
        l,r=[torch.autograd.grad(x.square().mean(),variables,allow_unused=True,retain_graph=True) for x in (ref,actual)]
        err=max(float((x-y).abs().max()) for x,y in zip(l,r) if x is not None)
        assert err<1e-9
        if mode in ('fixed','phase'):
            idx=torch.zeros((2,32),dtype=torch.long)
            q,k,_,_=m.project(idx)
            assert torch.allclose(k[:,:16]@k[:,:16].transpose(1,2),torch.eye(16,dtype=k.dtype),atol=1e-10)
            assert torch.allclose(k[:,:16],-k[:,16:])
        print(mode,'max absolute forward and gradient errors',float((actual-ref).detach().abs().max()),err)

def check_probability():
    gen=torch.Generator().manual_seed(778)
    A=torch.randn(8,8,generator=gen,dtype=torch.double)
    signs=torch.tensor(list(product((-1.,1.),repeat=8)),dtype=A.dtype)
    rho=A.diagonal()/A.norm(dim=1)
    exact=acc((signs@A.T)*signs).mean(0)
    tail=acc(A.diagonal()-signs@(A-torch.diag(A.diagonal())).T).mean(0)
    assert torch.equal(tail,exact)
    G=torch.randn(200000,8,generator=gen,dtype=A.dtype)
    discrepancy=float((acc((G@A.T)*G).mean(0)-(.5+rho.asin()/math.pi)).abs().max())
    assert discrepancy<.005
    print('Exact binary sign identity and Gaussian check',discrepancy)

if __name__=='__main__':
    check()
    check_data()
    check_probability()
