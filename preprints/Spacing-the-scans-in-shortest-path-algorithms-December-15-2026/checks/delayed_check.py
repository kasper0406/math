"""Exact checks for release times, spacing, late pressure and split rows."""
from itertools import product
from fractions import Fraction
from random import Random
from graph_tools import oracle
from delayed_forecast import projected, light_then_exit, priority
from delayed_rows import solve
from delayed_split import split
from delayed_pair import pair


def heavy(N,gate):
    # A growing chain of small improvements. At the main vertex, test
    # a large fan-out, then a cheap continuation alongside that fan-out.
    hub = N+1
    v = hub+1
    n = 3*N+3
    targets = range(v+N,v+2*N)
    e = [(x,x+1,1) for x in range(N)]
    j = len(e)
    e.append((hub,v,1))
    e += [(hub,x,1) for x in targets]
    if gate:
        e += [(0,hub,12*N),(1,hub,1)]
        e += [(i,v,6*N-2*i) for i in range(1,N+1)]
        e += [(i,i+1,1) for i in range(v,v+N-1)]
    else:
        e += [(i,hub,6*N-2*i) for i in range(1,N+1)]
    seeds = [0]+[None]*(n-1)
    first = [None]*n
    first[hub] = j
    kw = dict(height=[0]*n,cap=False,audit=True,warm=False)
    d,now = solve(n,e,seeds,period=[1]*n,**kw)
    f,late = solve(n,e,seeds,**kw)
    a,fast = split(n,e,seeds,first,**kw)
    assert a == d == f
    if gate:
        assert late.volume >= N*N//2 and fast.volume <= 20*n
    else:
        assert now.volume >= N*N and late.volume <= 20*n
    print("Delay","mixed row" if gate else "fan-out",N,"unit, spaced, split",
          now.volume,late.volume,fast.volume)


def scale_trap(k,both,pad):
    results = []
    for side in (0,1):
        n,e,s,_,_ = pair(k,both,side)
        for i in range(1,pad+1):
            e.append((0,n,Fraction(1,4**i)))
            if both:
                e.append((n,0,Fraction(1,4**i)))
            s.append(None)
            n += 1
        d,st = projected(n,e,cap=False,audit=True)
        assert d == oracle(n,e,s)
        results.append(st.volume)
        q,p = priority(n,e,s,cap=False,audit=True)
        assert q == d and max(p.visits) == 1
    assert max(results) >= (1 << (2*k-3))
    print("Delay unrelated scales",pad,"undirected" if both else "directed",results)


def main():
    arcs = [(x,y) for x in range(3) for y in range(3) if x != y]
    count = 0
    for row in product([None,0,2],repeat=6):
        e = [(x,y,w) for (x,y),w in zip(arcs,row) if w is not None]
        for s in product([None,-1,3],repeat=3):
            for warm in [False,True]:
                d,st = solve(3,e,s,cap=False,warm=warm,audit=True)
                count += 1
    print("Delay exhaustive",count)
    r = Random(8811)
    for i in range(2400):
        n = r.randrange(1,46)
        e = [(r.randrange(n),r.randrange(n),r.choice([0,10**70,Fraction(r.randrange(21),7)]))
             for _ in range(r.randrange(6*n))]
        s = [r.choice([None]*5+[r.randrange(-12,33)]) for _ in range(n)]
        first = [None]*n
        for j,(x,y,w) in enumerate(e):
            if r.randrange(3) == 1:
                first[x] = j
        h = [r.randrange(2*n) for _ in range(n)]
        b = [r.randrange(1,7) for _ in range(n)]
        kw = dict(warm=bool(i%2),cap=i%3 == 0,audit=True,height=h if i%5 else None)
        d,st = solve(n,e,s,period=b,**kw)
        assert split(n,e,s,first,**kw)[0] == d
        assert d == oracle(n,e,s)
        source = r.randrange(n)
        projected(n,e,source,cap=False,audit=True)
        assert priority(n,e,s,cap=False,audit=True)[0] == d
        a = min((w for x,y,w in e if w > 0),default=1)
        small = [(x,y,w) for x,y,w in e if 0 < w <= a+a]
        l = oracle(n,small,[0 if x == source else None for x in range(n)])
        expected = list(l)
        for x,y,w in e:
            if l[x] is not None and (expected[y] is None or l[x]+w < expected[y]):
                expected[y] = l[x]+w
        assert expected == light_then_exit(n,e,source)
    print("Delay varied heights, periods, splits, forecasts",2400)
    for gate in (False,True):
        heavy(256,gate)
    for both in (True,False):
        scale_trap(7,both,5)
        for n in (16,512,8192):
            e = [(0,i,3*i) for i in range(1,n)]+[(i,0,3*i if both else 1) for i in range(1,n)]
            d,st = solve(n,e,[0]+[None]*(n-1),audit=True)
            assert st.volume == 0 and d == [3*i for i in range(n)]
    print("Delay stars verified without any post-initial scans")


if __name__ == "__main__":
    main()
