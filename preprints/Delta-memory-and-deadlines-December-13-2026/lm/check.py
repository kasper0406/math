# concatenate after model.py
def verify():
    torch.set_num_threads(2)
    for knd in TYPES:
        torch.manual_seed(12)
        net=LM(knd).double()
        n=sum(p.numel() for p in net.parameters())
        m=net.blocks[0].mix
        x=torch.randn(2,35,W,dtype=torch.float64,requires_grad=True)
        y=m(x)
        q,k,v,a,b,g=m.project(x)
        if knd=='attention':
            yref=m.output((q@k.transpose(-1,-2)/math.sqrt(D)).masked_fill(torch.ones(35,35,dtype=torch.bool).triu(1),float('-inf')).softmax(-1)@v,g)
        else:
            state=torch.zeros(2,H,D,D,dtype=x.dtype)
            values=[]
            for j in range(35):
                state=state*a[:,:,j,None,None]
                col=k[:,:,j,:,None]
                state=state+col@(b[:,:,j,None,None]*(v[:,:,j,None,:]-col.transpose(-1,-2)@state))
                values.append(q[:,:,j,None,:]@state)
            yref=m.output(torch.cat(values,2),g)
        dy=torch.randn_like(y)
        grad=lambda obj:torch.autograd.grad(obj,x,dy)[0]
        err=float((y.detach()-yref.detach()).abs().max())
        ge=float((grad(y)-grad(yref)).abs().max())
        assert err<1e-8 and ge<1e-8
        assert torch.allclose(m(x[:,:19]),y[:,:19],atol=1e-8)
        block=net.blocks[-1]
        h=torch.randn(2,8,W,dtype=x.dtype)
        z=torch.randn(2,H,8,D,dtype=x.dtype)
        gate=None if knd=='attention' else h.sin()
        def f(value):
            v=h+block.mix.output(value,gate)
            return net.head(v+block.ff(v))
        delta=torch.randn_like(z)
        with torch.no_grad():
            _,jvp=torch.func.jvp(f,(z,),(delta,))
            fd=(f(z+1e-5*delta)-f(z-1e-5*delta))/2e-5
            e=float((fd-jvp).abs().max())
            assert e<1e-7
        print(knd,n,err,ge,e,flush=True)
verify()
