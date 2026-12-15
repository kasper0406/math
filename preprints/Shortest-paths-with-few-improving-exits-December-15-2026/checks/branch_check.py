from branch_walk import shortest, prefer, decompose, close, thresholds, fires, initial
import heapq
import itertools
from fractions import Fraction
from random import Random


def oracle(n, edges, seeds):
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        adj[x].append((y, w))
    d = list(seeds)
    heap = [(z, x) for x, z in enumerate(d) if z is not None]
    heapq.heapify(heap)
    while heap:
        value, x = heapq.heappop(heap)
        if value == d[x]:
            for y, w in adj[x]:
                z = value+w
                if d[y] is None or z < d[y]:
                    d[y] = z
                    heapq.heappush(heap, (z, y))
    return d


def check(n, edges, seeds, block=None, upper=None, tighten=True):
    ans, a = shortest(n, edges, seeds, upper, block, tighten)
    d = oracle(n, edges, seeds)
    assert ans == d, (n, edges, seeds, upper, ans, d, a)
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        if x != y:
            adj[x].append((y, w))
    u = initial(adj, seeds) if upper is None else upper
    f = prefer(adj, u)
    base = close(f, *decompose(f), u) if tighten else u
    t = thresholds(adj, base, f)
    expected = {x for x in range(n) if d[x] is not None and fires(t[x], d[x])}
    static = set(a.static)
    assert set(a.installed) == expected-static, (a, expected)
    assert len(a.installed) == len(expected-static)
    for x in expected:
        win = {e for e in adj[x] if d[x]+e[1] < u[e[0]]}
        assert d[x] < u[x] and f[x] in win and len(win) >= 2
    assert a.rebuilt < (len(a.installed)+1)*2*a.bound and a.visits <= a.rebuilt
    assert a.calls <= n+len(edges)
    assert all(d[x] == v for x, v in a.popped)
    assert all(s <= t for (_, s), (_, t) in zip(a.popped, a.popped[1:]))
    assert len(a.popped) == len({x for x, _ in a.popped}) <= len(static | expected)
    return a, sum(x != y for x, y in zip(base, d)), len(expected)


def suite():
    options = [(i, j) for i in range(3) for j in range(3) if i != j]
    count = 0
    for row in itertools.product([None, 0, 2], repeat=6):
        es = [(x, y, t) for (x, y), t in zip(options, row) if t is not None]
        for s in itertools.product([None, -1, 3], repeat=3):
            check(3, es, s, 2+(count % 3), tighten=count % 2 == 0)
            count += 1
    print("Branch exhaustive directed cases", count)
    rng = Random(31)
    total = max_rebuilt = max_visits = 0
    for i in range(2400):
        n = rng.randint(1, 68)
        es = [(rng.randrange(n), rng.randrange(n), rng.randrange(13))
              for _ in range(rng.randrange(7*n))]
        if i % 3 == 0:
            es += [(y, x, w) for x, y, w in es]
        if i % 7 == 0:
            es = [(x, y, Fraction(w, rng.randint(1, 5))) for x, y, w in es]
        seeds = [rng.randrange(-5, 90) if rng.random() < 0.1 else None
                 for _ in range(n)]
        seeds[0] = 0
        up = None
        if i % 2:
            up = [None if t is None else min(t+rng.randint(0, 120), seeds[x])
                  if seeds[x] is not None else t+rng.randint(0, 120)
                  for x, t in enumerate(oracle(n, es, seeds))]
        a, _, _ = check(n, es, seeds, [None, 1, 3, 5, n+1][i % 5], up, i % 4 < 2)
        total += len(a.installed)
        max_rebuilt = max(max_rebuilt, a.rebuilt)
        max_visits = max(max_visits, a.visits)
    assert total and max_visits
    print("Branch random cases 2400, installations", total, "max rebuild mass",
          max_rebuilt, "max discovery steps", max_visits)


if __name__ == "__main__":
    suite()
