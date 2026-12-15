"""Evaluate the same frozen forward passes by exploring from violated heads."""
from random import Random

from graph_tools import oracle
from round_growth import prepare, forward


def selective(g, start, audit=False):
    a = list(start)
    n = len(g)
    seen, indeg, f = [False]*n, [0]*n, list(a)
    charges = []

    def violations(rows):
        return [(y,a[x]+w) for x in rows for y,w in g[x] if a[x]+w < a[y]]

    pending = violations(range(n))
    while pending:
        touched = []
        for y,t in pending:
            if not seen[y]:
                seen[y] = True
                touched.append(y)
            if t < f[y]:
                f[y] = t
        for x in touched:
            for y,w in g[x]:
                if a[x] < a[y]:
                    if not seen[y]:
                        seen[y] = True
                        touched.append(y)
                    indeg[y] += 1
        q = [x for x in touched if indeg[x] == 0]
        for x in q:
            for y,w in g[x]:
                if a[x] < a[y]:
                    if f[x]+w < f[y]:
                        f[y] = f[x]+w
                    indeg[y] -= 1
                    if indeg[y] == 0:
                        q.append(y)
        assert len(q) == len(touched)
        if audit:
            assert f == forward(g,a)
        charges.append(sum(1+len(g[x]) for x in touched))
        for x in touched:
            a[x] = f[x]
            seen[x] = False
        pending = violations(touched)
        if audit:
            assert sorted(pending) == sorted(violations(range(n)))
    return a,charges


def repeat(r,both):
    # A slow chain, each of whose vertices can reach a common exact path
    # in the DAG. No cross arc ever makes a strict improvement.
    b = 4*r+8
    n = 2*r+2
    edges = [(0,i+1,b if i else 1) for i in range(r+1)]
    edges += [(i,i+1,1) for i in range(1,r+1)]
    edges += [(x,r+2,b) for x in range(1,r+2)]
    edges += [(0,r+1+i,b+i) for i in range(1,r+1)]
    edges += [(r+1+i,r+2+i,1) for i in range(1,r)]
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    s = [0]+[None]*(n-1)
    g,a,ids = prepare(n,edges,s,None)
    d,counts = selective(g,a,True)
    assert [d[i] for i in ids] == oracle(n,edges,s)
    assert len(counts) == r and min(counts) >= r+1
    print("Selective revisit", "undirected" if both else "directed",
          "r",r,"rounds",len(counts),"volume",sum(counts))


if __name__ == "__main__":
    rng = Random(1121)
    for it in range(2000):
        n = rng.randrange(1,81)
        s = [rng.randrange(-25,100) if rng.random() < 0.13 else None for _ in range(n)]
        edges = [(rng.randrange(n),rng.randrange(n),rng.randrange(11))
                 for _ in range(rng.randrange(n*6))]
        if it%2:
            edges += [(y,x,w) for x,y,w in edges]
        g,a,ids = prepare(n,edges,s,None)
        d,counts = selective(g,a,True)
        assert [d[i] if i is not None else None for i in ids] == oracle(n,edges,s)
    print("Selective 2000 complete sequences checked")
    for both in (True,False):
        for r in (16,64,256):
            repeat(r,both)
