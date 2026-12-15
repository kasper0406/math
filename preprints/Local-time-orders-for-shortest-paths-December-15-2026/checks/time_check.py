"""Cross-check both solvers, coverage with exceptions, and the graph reductions."""
from fractions import Fraction
from itertools import product
from random import Random

from graph_tools import oracle
from merge_repair import prepare,relax
from merge_check import levels
import origin_growth as roots
import time_arcs as times
import time_grid as grid


def depths(g,a,d,p,b,s=None):
    # Minimum number of uncovered arcs on tight paths from already correct labels.
    from collections import deque
    h = [0 if u == v else len(a) for u,v in zip(a,d)]
    q = deque(x for x,v in enumerate(h) if not v)
    while q:
        x = q.popleft()
        for y,w in g[x]:
            if d[x]+w == d[y]:
                miss = min(abs(p[x]-d[x]),abs(p[y]-d[y])) > b*w
                if s is not None:
                    miss = not (abs(p[y]-d[y]) <= b*s[y] and (s[y] <= w or (w == 0 and p[y] == d[y])))
                if h[x]+miss < h[y]:
                    h[y] = h[x]+miss
                    (q.append if miss else q.appendleft)(y)
    assert all(x < len(a) for x in h)
    return h


def check(n,edges,s,p,b,cap,i,rng):
    ref = oracle(n,edges,s)
    g,a,ids = prepare(n,edges,s,None)
    d,est = [None]*len(g),list(a)
    for x,v in enumerate(ids):
        if v is not None:
            d[v],est[v] = ref[x],p[x]
    events = times.schedule(g,est,b,True)
    h = depths(g,a,d,est,b)
    current = a
    for j in range(max(h,default=0)+1):
        f = times.sweep(events,current)
        assert f == times.sweep(sorted(events),current)
        assert all(d[x] <= t <= current[x] for x,t in enumerate(f))
        assert all(f[x] == d[x] for x,v in enumerate(h) if v <= j)
        if f == d:
            break
        current = relax(g,f)
    assert f == d
    assert times.solve(n,edges,s,p,width=b if i%2 else None,audit=True)[0] == ref
    steps = grid.incoming(g) if i%2 else [rng.randrange(11) for _ in g]
    dep = grid.grid(g,est,steps,b,audit=True)
    hh = depths(g,a,d,est,b,steps)
    current = a
    for j in range(max(hh,default=0)+1):
        f = grid.scan(dep,current)
        assert all(d[x] <= t <= current[x] for x,t in enumerate(f))
        assert all(f[x] == d[x] for x,v in enumerate(hh) if v <= j)
        if d == f:
            break
        current = relax(g,f)
    assert f == d
    assert grid.solve(n,edges,s,p,width=b if i%2 else None,audit=True)[0] == ref
    current = a
    h = levels(g,a,d)
    order = list(range(len(g)))
    rng.shuffle(order)
    for j in range(max(h,default=0)+1):
        blocked = None if i%3 else [rng.random() < 0.1 for _ in g]
        f,work = roots.trial(g,current,cap,None if i%2 else order,True,i%9,blocked)
        assert all(d[x] <= t <= current[x] for x,t in enumerate(f))
        assert all(f[x] == d[x] for x,v in enumerate(h) if v <= j)
        assert work.scans <= cap*len(g)
        if f == d:
            break
        current = relax(g,f)
    assert f == d
    assert roots.solve(n,edges,s,cap=cap,audit=True)[0] == ref


def main():
    rng = Random(2307)
    pairs = [(x,y) for x in range(3) for y in range(3) if x != y]
    i = 0
    for lengths in product((None,0,1,3), repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(pairs,lengths) if w is not None]
        for x in range(3):
            s = [0 if y == x else None for y in range(3)]
            check(3,edges,s,[4,-7,0],i%3,i%4,i,rng)
            i += 1
    print("Local schedules exhaustive",i)
    for i in range(2200):
        n = rng.randrange(1,54)
        seeds = [rng.randrange(-5,41) if rng.random()<0.14 else None for _ in range(n)]
        es = [(rng.randrange(n),rng.randrange(n),rng.randrange(16)) for _ in range(rng.randrange(n*5))]
        if i%4 == 0:
            es += [(y,x,w) for x,y,w in es]
        if i%13 == 0:
            es = [(x,y,Fraction(w,rng.randrange(1,8))) for x,y,w in es]
        d = oracle(n,es,seeds)
        p = [rng.randrange(-9,100) if x is None or rng.random() < .5 else x+rng.randrange(-2,3) for x in d]
        check(n,es,seeds,p,i%5,i%4,i,rng)
    print("Local schedules mixed 2200 checked")


if __name__ == "__main__":
    main()
