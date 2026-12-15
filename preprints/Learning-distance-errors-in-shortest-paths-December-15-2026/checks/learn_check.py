"""Cross-check learned intervals and the first missing optimum."""
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from random import Random
from learn_points import solve_points
from learn_slots import CyclicSlots, Key, cells, contains, scan, solve


def oracle(n, edges, seeds):
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        adj[x].append((y, w))
    dist = list(seeds)
    heap = []
    for v, z in enumerate(dist):
        if z is not None:
            heappush(heap, (z, v))
    while heap:
        z, v = heappop(heap)
        if z == dist[v]:
            for y, w in adj[v]:
                if dist[y] is None or z+w < dist[y]:
                    dist[y] = z+w
                    heappush(heap, (z+w, y))
    return dist


def compare(edges, seeds, h, k=None):
    n = len(seeds)
    correct = oracle(n, edges, seeds)
    got, work = solve(n, edges, seeds, h, fallback=False)
    assert got == correct and not work.heap
    assert all(correct[v] == z for v, z in work.misses)
    q = len(work.misses)
    assert len({v for v, _ in work.misses}) == q <= (n if k is None else k)
    assert work.passes == q+1
    r = max(map(len, h))
    assert work.slots <= 3*n*r*r*q*(q+1)//2
    assert work.links <= work.comparisons <= 3*len(edges)*r*r*q*(q+1)
    return work


def exhaustive():
    arcs = [(x,y) for x in range(3) for y in range(3) if x != y]
    for weights in product((None, 0, 1, 13), repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(arcs, weights) if w is not None]
        for s in range(3):
            seeds = [None]*3
            seeds[s] = 0
            compare(edges, seeds, [[71], [-11], [900]])
    print("Predictions: 12288 graph/source combinations including zero cycles")


def randomized():
    r = Random(999731)
    for i in range(1800):
        n = r.randrange(1, 27)
        edges = [(r.randrange(n),r.randrange(n),r.randrange(0 if i%2 else 1,17))
                 for _ in range(r.randrange(4*n+1))]
        seeds = [r.choice((None,None,0,r.randrange(9*n))) for _ in range(n)]
        if i % 11 == 0:
            edges = [(x, y, Fraction(w, 7)) for x,y,w in edges]
            seeds = [Fraction(z,11) if z is not None else None for z in seeds]
        if i % 3 == 0:
            h = [[r.randrange(-12*n,12*n)] for _ in range(n)]
            compare(edges, seeds, h)
            assert solve(n,edges,seeds,h)[0] == oracle(n,edges,seeds)
        else:
            d = oracle(n,edges,seeds)
            h = []
            for v, z in enumerate(d):
                row = [r.randrange(-7*n,31*n) for _ in range(r.randrange(1,4))]
                row[r.randrange(len(row))] = (z or 0) - r.choice((-10**65,0,10**18))
                h.append(row)
            compare(edges, seeds, h, 3)
    print("Predictions: 1800 random instances, 1200 with hidden forecast choices, 600 with fallback check")


def slots():
    rng = Random(85231)
    for _ in range(1500):
        n = rng.randrange(1, 16)
        # Zeros only into singleton rows, with smaller vertex number at tail.
        b = [rng.randrange(4) for _ in range(n)]
        edges = [(x,y,rng.randrange(max(b[y], int(x>=y)),7))
                 for x,y in [(rng.randrange(n),rng.randrange(n)) for _ in range(4*n)]]
        seeds = [rng.choice((None,None,rng.randrange(12))) for _ in range(n)]
        d = oracle(n,edges,seeds)
        rows = [cells(sorted(Key(rng.randrange(25)) for _ in range(rng.randrange(10))), w)
                for w in b]
        got, gap = scan(edges,seeds,rows)
        assert all(t is None or (z is not None and z <= t) for z,t in zip(d,got))
        missed = [z for row,z in zip(rows,d) if z is not None and
                  not any(contains(slot,z) for slot in row)]
        if gap is None:
            assert got == d and not missed
        else:
            v, z = gap
            assert z == d[v] == min(missed) and not any(contains(s,z) for s in rows[v])
    print("Predictions: 1500 independent partial covers and exact first-gap checks")


def stress():
    # The first feasible slot at the head can receive a cheaper record late
    # in input order. The graph of dependencies has to sort this out.
    edges = [(1,2,1),(0,2,7),(0,1,1)]
    assert scan(edges, [0,None,None], [cells([Key(x)],1) for x in range(3)]) == ([0,1,2], None)
    try:
        scan([(0,1,1),(1,0,1)], [0,None], [[(Key(0),Key(2))]]*2)
    except ValueError as ex:
        assert "Cyclic" in str(ex)
    else:
        raise AssertionError("A cyclic cover was accepted")
    n = 1200
    seeds = [0]+[None]*(n-1)
    edges = [(i,(i+1)%n,7) for i in range(n)]
    # One hidden correct alternative per vertex. Errors reach both endpoints
    # of diameter seven within each class. Wrong alternatives are unrelated.
    h = []
    for i in range(n):
        good = 7*i - ((-10**80 if i%2 else 10**80) + 7*((i//2)%2))
        h.append([good,31*i] if i%3 else [29*i,good])
    assert len(compare(edges,seeds,h,2).misses) == 2
    # A separated path forces one new center per reachable vertex.
    p = 40
    path = [(i,i+1,1) for i in range(p-1)]
    f = [[-11*i] for i in range(p)]
    w = compare(path, seeds[:p], f)
    assert len(w.misses) == p and w.passes == p+1
    assert solve(p,path,seeds[:p],f)[1].heap
    assert solve(p,path,seeds[:p],[[i] for i in range(p)])[1].heap is False
    print("Predictions: cyclic rejection, two groups on 1200 vertices, 40 successive misses")


def cycle_widths():
    # The only simple cycle has mean 7, with several zero arcs.
    n = 120
    edges = [(i,(i+1)%n,(0,1,20)[i%3]) for i in range(n)]
    seeds = [0]+[None]*(n-1)
    d = oracle(n,edges,seeds)
    h = [[d[i] - (7 if i%2 else 0)] for i in range(n)]
    out, work = solve(n,edges,seeds,h,widths=[7]*n,fallback=False)
    assert out == d and len(work.misses) == 1
    # Deliberately too large. A real cycle in the slots must trigger recovery.
    back = [(0,1,1),(1,0,1)]
    try:
        solve(2,back,[0,None],[[0],[0]],widths=[2,2],fallback=False)
    except CyclicSlots:
        pass
    else:
        raise AssertionError("Cyclic advice was not rejected")
    # Use isolated vertices to leave room in the automatic cap for the first pass.
    out, work = solve(64,back,[0]+[None]*63,[[0]]*64,widths=[2]*64)
    assert out == [0,1]+[None]*62 and work.heap and work.slots
    r = Random(7832401)
    for _ in range(500):
        n = r.randrange(2,26)
        pot = [r.randrange(50) for _ in range(n)]
        b = [r.randint(1,8) for _ in range(n)]
        # w >= b[y]+pot[y]-pot[x] certifies all cycle inequalities by telescoping.
        edges = [(x,y,max(0,b[y]+pot[y]-pot[x])+r.randrange(3))
                 for x,y in [(r.randrange(n),r.randrange(n)) for _ in range(3*n)]]
        seeds = [0]+[None]*(n-1)
        d = oracle(n,edges,seeds)
        h = [[(z or 0) - r.choice((0,100,101))] for z in d]
        out, work = solve(n,edges,seeds,h,widths=b,fallback=False)
        assert out == d and len(work.misses) <= 2
    print("Predictions: 500 width certificates, tight mean cycle, rejection and safe restart")


def point_checks():
    r = Random(197912)
    for i in range(3000):
        n = r.randrange(1,45)
        edges = [(r.randrange(n),r.randrange(n),r.randint(0,30))
                 for _ in range(r.randrange(6*n+1))]
        seeds = [r.choice((None,None,0,r.randint(1,90))) for _ in range(n)]
        d = oracle(n,edges,seeds)
        h = [((z or 0) - r.choice((0,-10**60,10**24)) if i%2 else r.randrange(-80,90))
             for z in d]
        true = {z-c for z,c in zip(d,h) if z is not None}
        got, work = solve_points(n,edges,seeds,h,fallback=False)
        k = len(true)
        assert not work.heap and d == got
        assert k == len(work.misses) and {z-h[v] for v,z in work.misses} == true
        assert all(z == d[v] for v,z in work.misses)
        assert work.sends <= n*k and work.arcs <= len(edges)*k and work.retreats <= n*k
        assert solve_points(n,edges,seeds,h)[0] == d
    print("Predictions: 3000 incremental exact-offset trials and 3000 capped replays")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exhaustive()
    randomized()
    slots()
    stress()
    cycle_widths()
    point_checks()
