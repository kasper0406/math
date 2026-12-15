"""Cross-check forest shortcut routing and exercise a delayed junction."""
from itertools import product
from random import Random
from fractions import Fraction

from branch_check import oracle
from branch_forest import shortest, initial
import branch_walk


def check(n, links, other, seeds, block=None, upper=None, tighten=True):
    free = []
    for x, y, a, b in links:
        if a is not None:
            free.append((x, y, a))
        if b is not None:
            free.append((y, x, b))
    edges = free + other
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        adj[x].append((y, w))
    u = initial(adj, seeds) if upper is None else upper
    assert all(t is not None for t in u)
    d = oracle(n, edges, seeds)
    base = oracle(n, free, u) if tighten else u
    real = {x for x, y, w in other if d[x] < base[x] and d[x]+w < base[y]}
    got, a = shortest(n, links, other, seeds, upper, block, tighten)
    assert got == d, (links, other, seeds, upper, d, got, a)
    assert set(a.installed) <= real <= set(a.static+a.installed+a.extra)
    assert len(a.installed) <= len(real)
    assert len(a.extra) <= len(a.installed)
    assert a.rebuilt <= len(real)*(a.bound-1)
    assert all(d[x] == t for x, t in a.popped)
    assert len(set(a.static+a.installed+a.extra)) == len(a.popped) == len(a.static+a.installed+a.extra)
    assert a.calls <= n+len(edges)
    return a, sum(x != y for x, y in zip(base, d)), len(real)


def small():
    n = 4
    count = 0
    for links in product([(0, 0), (1, 0), (0, None), (None, 2), (3, 1)], repeat=3):
        fs = [(i, i+1, a, b) for i, (a, b) in enumerate(links)]
        for row in product([None, 0, 2], repeat=4):
            es = [(x, y, w) for (x, y), w in zip([(0, 2), (3, 0), (1, 3), (2, 0)], row)
                  if w is not None]
            check(n, fs, es, [4, 8, 1, 5], 2+(count % 4), tighten=count % 2 == 0)
            count += 1
    print("Forest small asymmetric cases", count)


def fuzz():
    rng = Random(405)
    extras = late = actions = 0
    for i in range(3500):
        n = rng.randrange(2, 75)
        seeds = [0]+[None]*(n-1)
        links = []
        for x in range(1, n):
            if rng.randrange(10) == 0:
                continue
            y = rng.randrange(x)
            w = rng.randrange(10)
            a, b = [None, w, w][i % 3], [w, w, rng.randrange(6)][i % 3]
            if rng.randrange(2):
                links.append((y, x, b, a))
            else:
                links.append((x, y, a, b))
        es = [(0, x, rng.randrange(1, 150)) for x in range(1, n)]
        es += [(rng.randrange(n), rng.randrange(n), rng.randrange(13)) for _ in range(rng.randrange(4*n))]
        if i % 3 == 1:
            es += [(y, x, w) for x, y, w in es]
        if i % 7 == 0:
            es = [(x, y, Fraction(w, rng.randrange(1, 6))) for x, y, w in es]
        a, _, _ = check(n, links, es, seeds, [None, 2, 5, n+1, 1][i % 5], tighten=i % 2 == 0)
        extras += len(a.extra)
        actions += len(a.installed)
        late += int(any(u > v for (_, u), (_, v) in zip(a.popped, a.popped[1:])))
    print("Forest random cases 3500, installations", actions, "junctions", extras, "cost reversals", late)
    assert extras and late


if __name__ == "__main__":
    small()
    fuzz()
