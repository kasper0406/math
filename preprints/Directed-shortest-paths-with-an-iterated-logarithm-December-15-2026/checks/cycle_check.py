"""Finite corroboration of cycle_seeds.py. No special packages or data."""
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from random import Random

from cycle_seeds import partition, one_range, two_ranges, schedule, Work


def oracle(n, edges, initial):
    # Independent comparison heap. This function is never used by the solver.
    g = [[] for _ in range(n)]
    for x, y, w in edges:
        g[x].append((y, w))
    d = list(initial)
    q = []
    for x, z in enumerate(initial):
        if z is not None:
            heappush(q, (z, x))
    while q:
        z, x = heappop(q)
        if z != d[x]:
            continue
        for y, w in g[x]:
            if d[y] is None or z+w < d[y]:
                d[y] = z+w
                heappush(q, (d[y], y))
    return d


def audit_partition(g, k):
    rings, rem = partition(g, k)
    blocks = rem + [b for ring in rings for b in ring]
    assert sorted(x for b in blocks for x in b) == list(range(len(g)))
    rev = [[] for _ in g]
    for x in range(len(g)):
        for y, w in g[x]:
            rev[y].append((x, w))
    for block in blocks:
        assert 1 <= len(block) < k
        for adj in (g, rev):
            allowed = set(block)
            seen = {block[0]}
            q = [block[0]]
            for u in q:
                for v, _ in adj[u]:
                    if v in allowed and v not in seen:
                        q.append(v)
                        seen.add(v)
            assert seen == allowed
    for ring in rings:
        assert sum(map(len, ring)) >= k and len(ring) > 1
        for b, c in zip(ring, ring[1:]+ring[:1]):
            heads = set(c)
            assert any(y in heads for x in b for y, _ in g[x])
    pos = {x: i for i, b in enumerate(rem) for x in b}
    for x in pos:
        assert all(y not in pos or pos[x] <= pos[y] for y, _ in g[x])


def exhaustive():
    arcs = [(x, y) for x in range(4) for y in range(4) if x != y]
    for bits in product((False, True), repeat=len(arcs)):
        g = [[] for _ in range(4)]
        for bit, (x, y) in zip(bits, arcs):
            if bit:
                g[x].append((y, 1))
        for k in (2, 3, 4, 5):
            audit_partition(g, k)
    print("partition checks on all 4096 loopless four-vertex digraphs, 16384 partitions")


def seeded_checks():
    r = Random(29943137)
    for i in range(6000):
        n = r.randrange(1, 81)
        a = r.choice((1, 11, 1000003))
        edges = [(r.randrange(n), r.randrange(n), r.randint(a, 2*a))
                 for _ in range(r.randrange(6*n+1))]
        if i % 2:
            edges += [(j, (j+1) % n, r.randint(a, 2*a)) for j in range(n)]
        r.shuffle(edges)
        seeds = [r.choice((None, None, r.randrange(5*n*a), 10**80+r.randrange(a), n*a))
                 for _ in range(n)]
        if i % 31 == 0:
            edges = [(x, y, Fraction(w, 11)) for x, y, w in edges]
            seeds = [None if z is None else Fraction(z, 17) for z in seeds]
        assert one_range(n, edges, seeds, base=8)[0] == oracle(n, edges, seeds)
        g = [[] for _ in range(n)]
        for x, y, w in edges:
            g[x].append((y, w))
        audit_partition(g, r.randint(2, n+1))
        p = r.choice((2*a+1, 3*a, 17*a, 10**60))
        edges += [(r.randrange(n), r.randrange(n), r.randint(p, 2*p))
                  for _ in range(r.randrange(n+1))]
        assert two_ranges(n, edges, base=8)[0] == oracle(n, edges, [0]+[None]*(n-1))
    print("6000 random partitions and 12000 exact distance comparisons")


def stress():
    # A short last interval. The propagated bound can pass the actual cutoff.
    # A single jump to a sentinel beyond that final interval would cost three.
    ring = [list(range(4)), [4], [5]]
    slots = schedule([ring], [4, None, None, None, None, 7], 1, [5, 10, 11], Work())
    assert slots == [[(0, 4)], [(5, 7)], []]
    for n in (71, 701, 5001):
        # The shortest closed spanning walk has quadratic length.
        edges = [(j, j+1, 2) for j in range(n)]
        for j in range(n+1, 2*n+1):
            edges.extend([(n, j, 1), (j, 0, 2)])
        seeds = [None]*(n+1)+[(71*j) % n for j in range(n)]
        d, w = one_range(2*n+1, edges, seeds)
        assert d == oracle(2*n+1, edges, seeds)
        print("many returns", 2*n+1, w)
        edges.extend([(0, j, 10**80+13*j) for j in range(n+1, 2*n+1)])
        d, _ = two_ranges(2*n+1, edges)
        assert d == oracle(2*n+1, edges, [0]+[None]*(2*n))
    # A large ring of internally asymmetric components, many simultaneous
    # entries, self-loops, ties and adjacent slab endpoints.
    for n in (137, 1101, 40971):
        edges = [(x, (x+1) % n, 1+x % 2) for x in range(n)]
        edges += [(x, x-1, 2) for x in range(1, n) if x % 6]
        edges += [(x, x, 1) for x in range(n)]
        seeds = [(x*7) % 17 if x % 61 == 0 else None for x in range(n)]
        d, w = one_range(n, edges, seeds)
        assert d == oracle(n, edges, seeds)
        print("ring", n, w)
    # A full-size child at every scale. The solver as written has an
    # iterated-logarithm obstruction even on a bidirected unit star.
    n = 65537
    edges = [(0, x, 1) for x in range(1, n)]+[(x, 0, 1) for x in range(1, n)]
    d, w = one_range(n, edges, [0]*n)
    assert d == [0]*n and w.size == [3*n-2]*3
    print("full-size children", n, w.size)
    # This has recursive residual and window solves under a low cutoff.
    n = 2048
    edges = [(0, x, 1) for x in range(1, n)]+[(x, 0, 2) for x in range(1, n)]
    edges += [(x, x+1 if x % 10 else x-9, 1) for x in range(1, 2041)]
    seeds = [x % 41 for x in range(n)]
    d, w = one_range(n, edges, seeds, base=8)
    assert d == oracle(n, edges, seeds) and len(w.size) >= 3
    print("nested", n, w)


if __name__ == "__main__":
    exhaustive()
    seeded_checks()
    stress()
    print("cycle checks passed")
