"""Direct prefix oracles, randomized graphs and structured boundary tests."""
from fractions import Fraction
from itertools import product
from random import Random

from learn_check import oracle
from scale_search import Arc, Key, Work, bottleneck, minimum_bottleneck, pack, refine, solve, topo


def simple(n, low, edges):
    """First failed prefix in explicit sorted order, including ties by arc ID."""
    live = low[:]
    for x,y,a in sorted(edges,key=lambda edge: edge[2]):
        live.append((x,y))
        if len(topo(n,live)) < n:
            return a
    return None


def check_pivot(n, raw):
    keys = [(x,y,Key(w)) for x,y,w in raw]
    seq = [(x,y,Arc(w,i)) for i,(x,y,w) in enumerate(keys)]
    correct = simple(n,[],seq)
    work = Work()
    got,_ = bottleneck(n,keys,work)
    assert (got is None) == (correct is None)
    answer = minimum_bottleneck(n,keys)
    assert (answer is None) == (correct is None)
    if got is not None:
        assert got.num == correct.num
        assert not answer < correct.key and not correct.key < answer
    for (_,_,q),(_,_,p) in zip(work.stages,work.stages[1:]):
        assert 2*p <= q
    if work.core:
        n1,m1,k1 = work.stages[-1]
        assert n1+m1+k1 > 26*k1
    return work


def exhaustive():
    pairs = [(x,y) for x in range(3) for y in range(3) if x!=y]
    for values in product((None,-1,0,1), repeat=6):
        check_pivot(3,[(x,y,w) for (x,y),w in zip(pairs,values) if w is not None])
    print("Scale: 4096 exhaustive signed bottleneck tests")


def random_cycles():
    rng = Random(19785)
    for it in range(1800):
        n = rng.randint(1,34)
        raw = [(rng.randrange(n),rng.randrange(n),rng.randint(-12,12))
               for _ in range(rng.randrange(5*n+1))]
        check_pivot(n,raw)
        # Test the fallback directly with genuine fixed arcs.
        low = [(x,y) for x,y,w in raw if x < y and w <= 0]
        high = [(x,y,Arc(Key(w),i)) for i,(x,y,w) in enumerate(raw) if w > 0]
        if high:
            expected = simple(n,low,high)
            found = refine(n,low[:],high,None,Work())
            assert expected is found
        # The same compressed graph must answer arbitrary subsets of query arcs.
        s,small,quests,ids = pack(n,low,high)
        assert len(topo(s,small)) == s
        assert all(ids[x]>=0 and ids[y]>=0 for x,y,_ in high)
        for _ in range(4):
            pick = [rng.randrange(2) for _ in high]
            old = low+[(x,y) for (x,y,_),use in zip(high,pick) if use]
            new = small+[(x,y) for (x,y,_),use in zip(quests,pick) if use]
            assert (len(topo(s,new)) == s) == (len(topo(n,old)) == n)
    print("Scale: 1800 random bottlenecks and 7200 terminal-subset tests")


def distances():
    rng = Random(354816)
    slot = capped = 0
    for it in range(2400):
        n = rng.randint(2,35)
        c = rng.choice((1,2,3))
        # w >= b+potential[y]-potential[x] certifies cycle mean >= b.
        b = rng.randint(1,8)
        pot = [rng.randrange(30) for _ in range(n)]
        arcs = [(x,y,max(0,b+pot[y]-pot[x])+rng.randrange(3))
                for x,y in [(rng.randrange(n),rng.randrange(n)) for _ in range(3*n)]]
        seeds = [rng.choice((None,None,0,rng.randrange(100))) for _ in range(n)]
        if it%11 == 0:
            arcs = [(x,y,Fraction(w,11)) for x,y,w in arcs]
            seeds = [Fraction(z,5) if z is not None else None for z in seeds]
        d = oracle(n,arcs,seeds)
        h = [(z or 0)+10**70-Fraction(rng.randrange(1+c*b),11 if it%11==0 else 1)
             for z in d]
        out,work = solve(n,arcs,seeds,h,c=c,factor=c+1,fallback=False)
        assert d == out and not work.heap
        slot += int("slots" in work.probes)
        raw = [(x,y,rng.randint(0,20)) for x,y,_ in arcs]
        bad = [rng.randint(-1000,1000) for _ in range(n)]
        out,work = solve(n,raw,seeds,bad)
        assert out == oracle(n,raw,seeds)
        capped += int(work.heap)
    assert slot > 0 and capped > 0
    print("Scale: 2400 certified inputs,",slot,"slot solves, 2400 arbitrary forecasts,",capped,"heap restarts")


def stress():
    # A long directed path should collapse between the two remaining terminals.
    n = 10000
    low = [(x,x+1) for x in range(n-1)]
    s,arcs,remaining,_ = pack(n,low,[(n-1,0,0)])
    assert s == 2 and arcs == [(0,1)] and remaining == [(1,0,0)]
    # Most of the graph is a fixed DAG by the time the search pauses.
    n = 86
    dense = [(x,y,1) for x in range(n) for y in range(x+1,n)]
    seeds = [0]+[None]*(n-1)
    edges = dense+[(n-1,0,n)]
    got,work = solve(n,edges,seeds,[0]*n,factor=2,fallback=False)
    assert got == [0]+[1]*(n-1) and work.core and work.probes == ["slots"]
    assert not work.refine
    exact = check_pivot(n,edges)
    assert exact.core and exact.refine
    # A dense zero DAG survives. Source reaches the DAG at cost one.
    zero = [(x,x+1,0) for x in range(n-1)]+[(x,y,0) for x,y,_ in dense if y!=x+1]
    zero.extend([(n-1,0,n),(n,0,1)])
    got,w = solve(n+1,zero,[None]*n+[0],[0]*(n+1),fallback=False)
    assert got == [1]*n+[0] and w.core and w.refine and w.probes == ["nonpositive","dag"]
    got,t = solve(n+1,zero,[None]*n+[0],[1]*n+[0],fallback=False)
    assert got == [1]*n+[0] and t.probes == ["points"] and not t.refine
    ties = [(x,y,Key(0)) for x,y,_ in zero]
    tied = Work()
    assert minimum_bottleneck(n+1,ties,tied).p == 0 and tied.core and not tied.refine
    positive = [(x,y,1) for x,y,_ in zero[:-2]]+[(n-1,0,101*n),(n,0,100)]
    got,r = solve(n+1,positive,[None]*n+[0],[0]*(n+1),fallback=False)
    assert got == [100]+[101]*(n-1)+[0] and r.probes == ["miss","dag"]
    assert r.core == len(positive)+n+1 and r.core <= 10*(len(positive)-2-(n-1))
    print("Scale: strictly positive remainder", r.core, "and final distances",got[0],got[1],got[-1])
    print("Scale: 10000 to 2 vertices, dense early stop",work.core,
          "and dense residual",w.core,"with",w.refine,"bucket passes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exhaustive()
    random_cycles()
    distances()
    stress()
