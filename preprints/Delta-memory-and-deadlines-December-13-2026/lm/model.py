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
