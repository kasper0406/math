"""Proof-guided tests for the root algorithm. Oracle data is confined here."""
from fractions import Fraction
from itertools import product
from random import Random

from graph_tools import oracle
from merge_repair import prepare, propose, relax, solve


def levels(g, base, d):
    """Minimum pass index certified by tight predecessors and strict competition."""
    n = len(g)
    preds, outs, bad = [[] for _ in g], [[] for _ in g], [False]*n
    for x, row in enumerate(g):
        for y, w in row:
            if d[x]+w == d[y]:
                preds[y].append(x)
                outs[x].append(y)
            elif d[x]+w < base[y]:
                bad[y] = True
    left = list(map(len, preds))
    q = [x for x in range(n) if not left[x]]
    h = [None]*n
    for y in q:
        if d[y] == base[y]:
            h[y] = 0
        else:
            c = [h[x] for x in preds[y]]
            assert c
            h[y] = min(c)+1 if bad[y] else min(max(c), min(c)+1)
        for z in outs[y]:
            left[z] -= 1
            if left[z] == 0:
                q.append(z)
    assert len(q) == n
    return h


def check(n, edges, seeds, threshold=None, upper=None, limit=None):
    g, base, ids = prepare(n, edges, seeds, upper)
    ans = oracle(n, edges, seeds)
    d = [None]*len(g)
    for x, i in enumerate(ids):
        if i is not None:
            d[i] = ans[x]
    h = levels(g, base, d)
    bound = max(h, default=0)+1
    current = base
    for k in range(bound):
        v, work = propose(g, current, threshold)
        assert all(d[i] <= v[i] <= current[i] for i in range(len(d)))
        assert all(v[i] == d[i] for i, t in enumerate(h) if t <= k), (k, h, v, d, g, base)
        assert work.extracted <= sum(d[x]+w < current[y] for x, row in enumerate(g) for y,w in row)
        assert work.calls <= sum(map(len, g))
        assert sorted(work.order) == list(range(len(g)))
        for x, row in enumerate(g):
            for y, w in row:
                if v[x]+w < v[y]:
                    assert v[y] < current[y] and any(v[z]+b == v[y] for z, rs in enumerate(g) for dest,b in rs if dest == y)
        current = relax(g, v)
        if current == v:
            break
    assert v == d
    out, passes, tail = solve(n, edges, seeds, upper, limit, threshold)
    assert out == ans, (n, edges, seeds, upper, out, ans)
    assert len(passes) <= bound
    if len(passes) >= bound:
        assert tail == 0
    return bound, len(passes), tail, sum(x != y for x,y in zip(base,d))


def main():
    pairs = [(x,y) for x in range(3) for y in range(3) if x != y]
    cnt = 0
    for w in product((None,0,1,3), repeat=6):
        edges = [(x,y,z) for (x,y),z in zip(pairs,w) if z is not None]
        for s in range(3):
            start = [0 if x == s else None for x in range(3)]
            check(3,edges,start,1+cnt%7,limit=cnt%3)
            cnt += 1
    print("Mergers exhaustive", cnt)
    rng = Random(213)
    best = trials = fallback = protected = 0
    for i in range(3200):
        n = rng.randrange(1,75)
        seeds = [rng.randrange(-3,50) if rng.random()<0.1 else None for _ in range(n)]
        es = [(rng.randrange(n),rng.randrange(n),rng.randrange(20)) for _ in range(rng.randrange(n*6))]
        if i%4 == 0:
            es += [(y,x,w) for x,y,w in es]
        if i%7 == 0:
            es = [(x,y,Fraction(w,rng.randrange(1,9))) for x,y,w in es]
        upper = None
        if i%2:
            upper = [None if t is None else t+rng.randrange(8) for t in oracle(n,es,seeds)]
        h,c,r,e = check(n,es,seeds,[None,3,7,12,100000][i%5],upper,[0,1,2,None,None][i%5])
        best = max(best,h)
        trials = max(trials,c)
        fallback += bool(r)
        protected += h == 1 and e > 0
    print("Mergers mixed 3200, max certified passes", best, "max run", trials, "fallback",fallback,
          "one-pass nontrivial", protected)


if __name__ == "__main__":
    main()
