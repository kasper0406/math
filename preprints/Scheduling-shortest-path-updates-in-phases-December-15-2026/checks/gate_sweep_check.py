"""Cross-check circular sweeps and the general graph reduction."""
from random import Random
from fractions import Fraction
from gate_sweep import Layers, Forest, solve, automatic
from gate_branch import build
from gate_diamond import chains
from graph_tools import oracle


def trials():
    rng = Random(2471)
    def cost():
        return Fraction(rng.randrange(9),rng.randrange(1,7))
    for mode in ("forest","layers","skips"):
        for _ in range(400):
            n = rng.randrange(1,60)
            h = [0]*n
            rows = [[] for _ in range(n)]
            for x in range(1,n):
                y = rng.randrange(x)
                h[x] = h[y]+1
                if mode=="forest":
                    take = rng.randrange(4)
                    if take&1:
                        rows[y].append((x,cost()))
                    if take&2:
                        rows[x].append((y,cost()))
                else:
                    for _ in range(rng.randrange(6)):
                        y = rng.randrange(x)
                        if h[y]+1==h[x] or (mode=="skips" and h[y]<h[x]):
                            rows[y].append((x,cost()))
            if mode=="skips":
                h = [j**3 for j in h]
            shift = rng.randrange(-10000000,10000000)
            h = [s+shift for s in h]
            edges = [(x,y,w) for x,row in enumerate(rows) for y,w in row]
            ix = (Forest if mode=="forest" else Layers)(h,rows)
            d = [None]*n
            a = d[:]
            for t in range(15):
                offers = [(rng.randrange(n),cost()-t//4) for _ in range(rng.randrange(9))]
                for x,z in offers:
                    if a[x] is None or z<a[x]:
                        a[x] = z
                d0 = d[:]
                changed = ix.batch(d,offers)
                assert d==oracle(n,edges,a)
                assert sorted(changed)==[x for x in range(n) if d[x]!=d0[x]]
                V = sum(1+len(rows[x]) for x in changed)
                for obj in ([ix.up,ix.down] if mode=="forest" else [ix]):
                    S = max(h)-min(h) if mode=="skips" else 0
                    assert sum(m for m,_,_ in obj.trials)<=4*(len(offers)+V+S)
                    assert not any(obj.pending) and all(z is None for z in obj.price)
            if mode=="forest":
                extra = [(rng.randrange(n),rng.randrange(n),cost()) for _ in range(2*n)]
                seed = [cost() if rng.randrange(3)==0 else None for _ in range(n)]
                for cap in (True,False):
                    ans,st = solve(n,edges+extra,seed,h,[True]*len(edges)+[False]*len(extra),cap)
                    assert ans==oracle(n,edges+extra,seed)
                    assert automatic(n,edges+extra,seed,cap)[0]==ans
        print(mode,400*15,"batches")
    print("Random forest reductions against heap",1600)


def boundary():
    # Two equal-residue endpoints. The final arrival must wait for the next sweep.
    ix = Layers([7,15],[[(1,0)],[]])
    d = [None,None]
    assert ix.batch(d,[(0,0)]*8)==[0,1] and d==[0,0]
    assert ix.trials==[(8,3,True)]
    # Three equal residues leave pending work after two sweeps.
    ix = Layers([7,15,23],[[(1,0)],[(2,0)],[]])
    d = [None]*3
    assert ix.batch(d,[(0,0)]*8)==[0,1,2] and d==[0]*3
    assert ix.trials==[(8,4,False),(16,5,True)]
    n = 32768
    ix = Layers(range(n),[[(i+1,0)] for i in range(n-1)]+[[]])
    d = [None]*n
    assert ix.batch(d,[(0,0)])==list(range(n))
    print("Length",n,"unit chain, trials and total bucket widths",len(ix.trials),sum(m for m,_,_ in ix.trials))
    for j in range(1,n+1):
        assert ix.batch(d,[(n-1,-j)])==[n-1]
        assert ix.trials==[(1,1,True)]
    print(n,"terminal-only batches at one bucket")


def escape():
    for b,h in [(1,3),(1,8),(1,12),(2,5),(3,4)]:
        for orient in (True,False):
            edges,g,seed,answer,lev = build(h,b,orient)
            off = len(g)-len(lev)
            depth = [0]*off+lev
            selected = [x>=off and y>=off for x,y,_ in edges]
            d,st = solve(len(g),edges,seed,depth,selected)
            assert d==answer and not st.fallback and max(st.visits)==1
            d,st = automatic(len(g),edges,seed)
            assert d==answer and not st.fallback and max(st.visits)==1
    print("Automatic forest on the ten branching graphs, one record per vertex")


def miss():
    for both in [True,False]:
        for N in [8,32,128]:
            n,e,seeds,parts = chains(2,N,both,True)
            ans,st = automatic(n,e,seeds,cap=False)
            assert ans==oracle(n,e,seeds)
            for joints,_,_ in parts:
                assert [st.visits[x] for x in joints]==[1]+[i+2 for i in range(1,N+1)]
            print("Junction visits with automatic selection",both,N,
                  sum(st.visits[x] for joints,_,_ in parts for x in joints))


if __name__=="__main__":
    boundary()
    trials()
    escape()
    miss()
