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
