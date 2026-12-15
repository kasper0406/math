"""Cross-check phase outputs and sparse updates against independent oracles."""
from fractions import Fraction
from itertools import product
from random import Random
from graph_tools import oracle
from delayed_remote import decoys,remote,pair
from delayed_rows import tree
from gate_stream import solve,margin
from gate_tree import Index,solve as by_tree,improves,threads
from gate_diamond import chains


def profiles(n,arcs,a):
    # Dense reference recurrence. Each arc has an arrival test.
    hist = []
    b = a[:]
    while True:
        for _ in range(n):
            new = b[:]
            for x,y,w,check in arcs:
                if b[x] is not None:
                    z = b[x]+w
                    if improves(z,new[y]) and check(x,y,w,z,a):
                        new[y] = z
            if new==b:
                break
            b = new
        hist.append(b)
        new = b[:]
        for x,y,w,_ in arcs:
            if b[x] is not None and improves(b[x]+w,new[y]):
                new[y] = b[x]+w
        if new==b:
            return hist
        b = new
        assert len(hist) <= n


def yes(*args):
    return True


def no(*args):
    return False


def check(n,e,s,rng=None):
    g = [[] for _ in s]
    for x,y,w in e:
        g[x].append((y,w))
    a = tree(g,s)
    d = oracle(n,e,s)
    hist = profiles(n,[(x,y,w,margin) for x,y,w in e],a)
    for jump in [False,True]:
        receipt = []
        sol,st = solve(n,e,s,jump=jump,cap=False,history=receipt)
        assert sol==d and receipt==hist
        assert st.volume == sum((1+len(g[x]))*st.visits[x] for x in range(n))
    if rng and rng.randrange(2):
        f = [rng.randrange(len(r)) if r else None for r in g]
    else:
        f = None
    ids = threads(g,a) if f is None else f
    ref = profiles(n,[(x,y,w,yes if i==ids[x] else no)
                      for x,row in enumerate(g) for i,(y,w) in enumerate(row)],a)
    receipt = []
    sol,st = by_tree(n,e,s,free=f,cap=False,history=receipt)
    assert sol == d and (receipt==ref or all(z is None for z in d) and not receipt)
    assert st.cells<=6*sum(st.visits) and st.slots<=3*n
    prev = [None]*n
    visits = [0]*n
    for v in ref:
        for x in range(n):
            visits[x] += prev[x] != v[x]
        prev = v
    assert st.visits == visits


def dynamic():
    r=Random(62)
    for _ in range(1500):
        n = r.randrange(1,151)
        f = [(r.randrange(n),r.randrange(20)) if r.random()<0.9 else None for _ in range(n)]
        e = [(x,*p) for x,p in enumerate(f) if p]
        ix = Index(f)
        d = [None]*n
        for j in range(12):
            a = d[:]
            offers = [(r.randrange(n),r.randrange(-100*j,500)) for _ in range(r.randrange(20))]
            for x,z in offers:
                if improves(z,a[x]):
                    a[x] = z
            true = oracle(n,e,a)
            before = d[:]
            changed = ix.batch(d,offers)
            assert d==true and sorted(changed)==[x for x in range(n) if d[x]!=before[x]]
    print("Batched updates",18000)
    for n in [64,1024,32768]:
        f = [(x-1,0) if x else None for x in range(n)]
        ix = Index(f)
        d = [0]*n
        ans = ix.batch(d,[(i,-i-1) for i in range(n)])
        assert len(ans)==n and d==[-n]*n and sum(ix.sizes)<=3*n
        # A series of singleton improvements at the root must remain sparse.
        ticks = sum(ix.sizes)
        for i in range(n):
            assert ix.batch(d,[(0,-n-1-i)])==[0] and ix.sizes==[1]
        print("Chain",n,"slots",ix.slots,"first batch",ticks,"singleton work",n)


def leaves(q,N,both):
    n,e,s,parts = chains(q,N,both,True)
    base = n
    extra = []
    parent = {y:(x,w) for x,y,w in e if x<parts[0][0][0]-1 and y>=parts[0][0][0]}
    for js,_,_ in parts:
        for x in range(js[0],js[-1]+1):
            u,w = parent[x]
            for _ in range(2):
                extra.extend([(x,n,2),(n,x,2),(u,n,w),(n,u,w)])
                n += 1
    return n,extra+e,s+[None]*(n-base),parts


def stress():
    for both in [False,True]:
        for fn in [pair,remote,decoys]:
            for side in range(2):
                n,e,s=fn(8,both,side)[:3]
                d1,p=solve(n,e,s,cap=False,jump=False)
                d2,r=solve(n,e,s,cap=False)
                assert d1==d2==oracle(n,e,s) and max(r.visits)<=2
                print("Adaptive",fn.__name__,both,side,"without / with DAG",sum(p.visits),sum(r.visits))
        for N in [16,64,256]:
            n,e,s,parts=leaves(2,N,both)
            ref=oracle(n,e,s)
            d,st=by_tree(n,e,s,cap=False)
            assert d==ref and all(st.visits[x]==j+2 for js,_,_ in parts for j,x in enumerate(js))
            alt,z=solve(n,e,s,cap=False)
            assert alt==ref and sum(z.visits)>N*N//2
            print("Private leaves",both,N,"tree, margin",sum(st.visits),sum(z.visits))
            if N==256:
                for method in [by_tree,solve]:
                    d,capped = method(n,e,s)
                    assert d==ref and capped.fallback
                    print("Cap",method.__module__,capped.volume,capped.pops)


def main():
    arcs = [(x,y) for x in range(3) for y in range(3) if x!=y]
    count=0
    for row in product([None,0,2],repeat=6):
        e = [(x,y,w) for (x,y),w in zip(arcs,row) if w is not None]
        for s in product([None,-1,3],repeat=3):
            check(3,e,list(s))
            count += 1
    print("Exhaustive profiles",count)
    r = Random(628)
    for _ in range(2200):
        n = r.randrange(1,51)
        e = [(r.randrange(n),r.randrange(n),Fraction(r.randrange(14),r.randrange(1,8)))
              for _ in range(r.randrange(6*n+1))]
        s = [r.randrange(-10,30) if r.random()<0.3 else None for _ in range(n)]
        check(n,e,s,r)
    print("Fractional profiles",2200)
    dynamic()
    stress()


if __name__=="__main__":
    main()
