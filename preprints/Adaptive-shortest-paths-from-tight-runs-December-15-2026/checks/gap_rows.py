"""Unsorted gap batches. Disable the cap only for the quadratic experiment."""
from dataclasses import dataclass, field
from profile_batches import BatchHeap, Offset


@dataclass
class Work:
    expanded: list = field(default_factory=list)
    deleted: list = field(default_factory=list)
    scans: int = 0


def solve(n,edges,starts,*,capped=True):
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w < 0:
            raise ValueError("Negative lengths are unsupported")
        g[x].append((y,w))
    a = list(starts)
    assert len(a) == n
    heap = BatchHeap(n)
    gap,via = [None]*n,[None]*n
    done = [False]*n
    work = Work()

    def expose(x):
        work.scans += len(g[x])
        for y,w in g[x]:
            z = a[x]+w
            if (a[y] is None or z < a[y]) and (gap[y] is None or z < gap[y]):
                gap[y],via[y] = z,x
                heap.offer(y,Offset(z,0))

    for v,z in enumerate(a):
        if z is not None:
            expose(v)
    while heap:
        y0 = heap.best.v
        x = via[y0]
        # A first gap proves both endpoints optimal. A given row only
        # gets one chance to assign other vertices speculatively.
        changed,retire = [],[]
        if not done[x]:
            done[x] = True
            work.expanded.append(x)
            work.scans += len(g[x])
            for y,w in g[x]:
                z = a[x]+w
                if capped:
                    if a[y] is None and gap[y] == z:
                        changed.append(y)
                        a[y] = z
                        retire.append(y)
                        gap[y] = None
                elif a[y] is None or z < a[y]:
                    assert not done[y] and gap[y] is not None and gap[y] <= z
                    changed.append(y)
                    a[y] = z
                    if z == gap[y]:
                        retire.append(y)
                        gap[y] = None
        if gap[y0] is not None:
            assert capped and not done[y0]
            a[y0] = gap[y0]
            gap[y0] = None
            changed.append(y0)
            retire.append(y0)
        assert y0 in retire
        work.deleted.append(len(retire))
        heap.discard(retire)
        for y in changed:
            expose(y)
    if capped:
        assert sum(work.deleted) <= 2*n
        assert work.scans <= 3*sum(map(len,g))
    return a,work


def check():
    from run_check import oracle
    from random import Random
    from itertools import permutations, product
    rows = list(permutations(range(3),2))
    for weights in product((None,0,1,7),repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(rows,weights) if w is not None]
        for s in range(3):
            start = [0 if x == s else None for x in range(3)]
            assert solve(3,edges,start)[0] == oracle(3,edges,start)
    rng = Random(749003)
    for _ in range(2000):
        n = rng.randrange(1,70)
        start = [rng.choice([None,None,rng.randrange(-7,100)]) for i in range(n)]
        edges = [(rng.randrange(n),rng.randrange(n),rng.randrange(6)) for i in range(4*n)]
        d,t = solve(n,edges,start)
        assert d == oracle(n,edges,start)
        assert len(t.expanded) == len(set(t.expanded))
        assert all(any(x==v and d[y]==d[v]+w for x,y,w in edges) for v in t.expanded)
    print("Gaps: 12288 exhaustive and 2000 random cases")
    n = 10000
    edges = [(0,x,n-x) for x in range(1,n)]
    for e in (edges,edges+[(y,x,w) for x,y,w in edges]):
        d,t = solve(n,e,[0]+[None]*(n-1))
        assert t.deleted == [n-1] and d == [0]+list(range(n-1,0,-1))
        print("Gaps: star",len(e),"arcs,",len(t.expanded),"expansion,",t.scans,"scans")
    # First lengths in (1,2), second lengths exactly 2. Once the source
    # row is assigned, the selected tails reveal the sorted permutation.
    from fractions import Fraction
    from path_runs import distances
    k = 509
    costs = list(range(1,k+1))
    rng.shuffle(costs)
    order = sorted(range(1,k+1),key=lambda i:costs[i-1])
    star = [(0,i,1+Fraction(c,k+1)) for i,c in enumerate(costs,1)]
    star += [(i,i+k,2) for i in range(1,k+1)]
    for e in (star,star+[(y,x,w) for x,y,w in star]):
        d,t = solve(2*k+1,e,[0]+[None]*(2*k))
        v,runs = distances(2*k+1,e)
        assert v == d == oracle(2*k+1,e,[0]+[None]*(2*k))
        assert t.expanded == [0]+order and t.deleted == [k]+[1]*k
        assert runs.order == [0]+order+[i+k for i in order]
    print("Gaps: both solvers recovered the 509-spoke permutation in both orientations")
    for k in (64,128,256,512):
        edges = [(x,x+1,1) for x in range(k)]
        edges += [(x,k+1,3*k-2*x) for x in range(k+1)]
        edges += [(k+1,v,1) for v in range(k+2,2*k+2)]
        start = [0]+[None]*(2*k+1)
        d,t = solve(2*k+2,edges,start,capped=False)
        assert d == oracle(2*k+2,edges,start) and t.scans == k*(k+1)+5*k+2
        ans,b = solve(2*k+2,edges,start)
        assert ans == d
        print("Gaps: repeated hub",len(edges),"arcs,",t.scans,"uncapped scans,",b.scans,"capped")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
