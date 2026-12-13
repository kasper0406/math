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
