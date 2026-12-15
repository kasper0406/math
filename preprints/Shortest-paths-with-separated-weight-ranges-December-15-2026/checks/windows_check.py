"""Cross-check exact arithmetic, coverage, work counters and fallback paths."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from walk_windows import solve


def oracle(n, edges, seeds, undirected):
    # Bellman-Ford, using only previous-round estimates.
    d = list(seeds)
    arcs = edges + ([(v, u, w) for u, v, w in edges] if undirected else [])
    for _ in range(n-1):
        old = d.copy()
        for u, v, w in arcs:
            if old[u] is not None and (d[v] is None or old[u]+w < d[v]):
                d[v] = old[u]+w
        if d == old:
            break
    return d


def check(n, edges, costs=None, undirected=True, strict=True):
    if costs is None:
        costs = [0]+[None]*(n-1)
    d, w = solve(n, edges, costs, undirected=undirected, strict=strict, audit=True)
    ref = oracle(n, edges, costs, undirected)
    assert ref == d, (n, edges, costs, undirected, d, ref)
    assert w.heap == (not strict)
    assert w.arcs <= (2 if undirected else 1)*len(edges)
    return w


def exhaustive():
    count = 0
    pairs = list(combinations(range(4), 2))
    for weights in product((None, 0, 1, 2, 11), repeat=6):
        edges = [(u, v, w) for (u, v), w in zip(pairs, weights) if w is not None]
        for c in ([0, None, None, None], [1000, 5, None, 2], [None, None, 1, 7]):
            check(4, edges, c)
            count += 1
    return count


def random_checks():
    r = Random(3787103)
    count = 0
    for und in (False, True):
        for case in range(3000):
            n = r.randrange(7, 45)
            anchors = [10]
            for _ in range(r.randrange(6)):
                anchors.append(anchors[-1]*r.choice([3, 5, 12, 1000007]))
            e = []
            for _ in range(r.randrange(2*n)):
                a = r.choice(anchors)
                if und:
                    e.append((r.randrange(n), r.randrange(n), a+r.randrange(a+1)))
                else:
                    # Each directed cycle stays in one group even at small gaps.
                    vertices = r.choices(range(n), k=r.randrange(1, 7))
                    w = a+r.randrange(a+1)
                    for x, y in zip(vertices, vertices[1:]+vertices[:1]):
                        e.append((x, y, w))
            r.shuffle(e)
            c = [None if r.randrange(3) else r.randrange(3*r.choice(anchors)) for _ in range(n)]
            if case % 53 == 0:
                e = [(x, y, Fraction(w, 7)) for x, y, w in e]
                c = [Fraction(x, 11) if x is not None else x for x in c]
            w = check(n, e, c, und)
            assert w.bands <= len(anchors)
            count += 1
    return count


def one_way():
    # The heaviest arcs may point in arbitrary directions. Light components
    # are cycles at successively wider scales. Start at just one vertex.
    r = Random(53881)
    count = 0
    for _ in range(1500):
        n = r.randrange(7, 90)
        e = []
        a = 1
        for _ in range(r.randrange(6)):
            for _ in range(r.randrange(n//4)):
                cycle = r.choices(range(n), k=r.randrange(1, 8))
                for u, v in zip(cycle, cycle[1:]+cycle[:1]):
                    e.append((u, v, r.randint(a, 2*a)))
            a *= r.choice((5, 6, 9, 15, 137, 10**10))
        e += [(0, 1, a)]
        e += [(r.randrange(n), r.randrange(n), r.randint(a, 2*a)) for _ in range(2*n)]
        r.shuffle(e)
        check(n, e, undirected=False)
        count += 1
    return count


def dag_links():
    r = Random(7678)
    for case in range(2000):
        n = r.randrange(8, 77)
        perm = list(range(n))
        r.shuffle(perm)
        e = []
        i = 0
        while i < n:
            j = min(i+r.randrange(1, 9), n)
            for u, v in zip(perm[i:j], perm[i+1:j]+[perm[i]]):
                e.append((u, v, r.randrange(10, 21)))
                for _ in range(r.randrange(4)):
                    if j < n:
                        e.append((u, perm[r.randrange(j, n)], r.randrange(10, 21)))
            i = j
        a = r.choice((42, 51, 101, 1000, 10**30))
        e += [(r.randrange(n), r.randrange(n), r.randint(a, 2*a)) for _ in range(n)]
        r.shuffle(e)
        w = check(n, e, undirected=False)
        assert w.bands == 2 and w.found >= 1
    return 2000


def reductions():
    from window_reduction import components, one_via_two, two_via_one

    def one(n, arcs, seeds):
        assert len(set(components(n, arcs))) == 1
        lo = min(w for _, _, w in arcs)
        assert 0 < lo and max(w for _, _, w in arcs) <= lo+lo
        return oracle(n, arcs, seeds, False)

    def two(n, arcs):
        # Check the augmented graph without reusing the forward reduction.
        a = min(w for _, _, w in arcs)
        rest = [w for _, _, w in arcs if w > 2*a]
        assert a > 0 and (not rest or max(rest) <= 2*min(rest))
        return oracle(n, arcs, [0]+[None]*(n-1), False)

    r = Random(340839)
    for j in range(2500):
        n = r.randrange(2, 55)
        a = r.choice((5, 11, 42, 1000001))
        p = r.choice((2*a+1, 3*a, 20*a, 10**55))
        e = [(r.randrange(n), r.randrange(n), r.randint(a, 2*a))
             for _ in range(r.randrange(4*n))]
        starts = [None if r.randrange(3) else r.randrange(p) for _ in range(n)]
        assert one_via_two(n, e, starts, two) == oracle(n, e, starts, False)
        e += [(r.randrange(n), r.randrange(n), r.randint(p, 2*p))
              for _ in range(r.randrange(n+1))]
        d, _, _ = two_via_one(n, e, one)
        assert d == oracle(n, e, [0]+[None]*(n-1), False)
    return 5000


def stress():
    check(1, [], [None])
    check(3, [(0, 1, 1), (1, 2, 2), (2, 0, 1)], [10**80, 5, 0], False)
    check(3, [(0, 1, 1), (1, 2, 3)], undirected=False)
    check(3, [(0, 1, 1), (1, 0, 1), (0, 1, 1), (1, 2, 5)],
          undirected=False, strict=False)
    check(3, [(0, 1, 1), (1, 0, 2), (1, 2, 30)], undirected=False)
    check(2, [(0, 1, 0)], undirected=False, strict=False)
    check(2, [(0, 1, x) for x in (10, 1000, 100000)], strict=False)
    # Force many light exits, returns and repeated visits to a light component.
    n = 257
    for gap in (5, 6, 9, 17, 100, 10**80):
        for und in (True, False):
            edges = [(i, (i+1) % n, 1+i % 2) for i in range(n)]
            edges += [(i, (i+31) % n, gap) for i in range(n)]
            w = check(n, edges, [None]*(n-1)+[0], und)
            if gap == 9:
                assert w.returns and w.visits > w.walks
    # Distinct weights, two intervals, all vertices incident to both.
    n = 1024
    edges = [(i, (i+1) % n, n+i) for i in range(n)]
    edges += [(i, (i+45) % n, 10**120+i) for i in range(n)]
    for und in (True, False):
        w = check(n, edges, [None]*(n-1)+[0], und)
        assert w.bands == 2
        print("two ranges", "undirected" if und else "directed", w)
    # A multitude of simultaneous entries at arbitrary offsets inside
    # a single heavy window. Most initial costs exceed the light horizon.
    n = 503
    e = [(v, 1+v % (n-1), 1+v % 2) for v in range(1, n)]
    e += [(0, v, 10**50 + (v*77 % n)**6) for v in range(1, n)]
    check(n, e, undirected=False)
    # Many levels. The stack is independent of Python's recursion limit.
    n = 71
    check(n, [(i, i+1, 3**i) for i in range(n-1)])


if __name__ == "__main__":
    print("exhaustive", exhaustive(), flush=True)
    print("random", random_checks(), flush=True)
    print("one-way top layer", one_way(), flush=True)
    print("light SCCs with arbitrary forward links", dag_links(), flush=True)
    print("reduction checks", reductions(), flush=True)
    stress()
    print("window checks passed")
