"""Indexed exact distances via the first improving alternative on a successor walk.

Input vertices are 0,...,n-1. Edges have nonnegative weights. Use two arcs
for an undirected edge. A supplied D must dominate the true distances, be
finite on reachable vertices, None elsewhere, and no greater than the seeds.
No real differences, divisions, or conversions to indices are used.
"""
from collections import deque
from dataclasses import dataclass, field

from clock_queues import FibHeap


@dataclass
class Work:
    bound: int
    static: list = field(default_factory=list)
    installed: list = field(default_factory=list)
    popped: list = field(default_factory=list)
    parts: list = field(default_factory=list)
    calls: int = 0
    visits: int = 0
    rebuilt: int = 0


def initial(adj, seeds):
    """First-discovery upper bounds. The choice of order is immaterial."""
    d = list(seeds)
    q = deque(i for i, t in enumerate(d) if t is not None)
    while q:
        x = q.popleft()
        for y, w in adj[x]:
            if d[y] is None:
                d[y] = d[x] + w
                q.append(y)
    return d


def decompose(f):
    """Order toward roots, followed by cycles in successor order."""
    deg = [0]*len(f)
    for a in f:
        if a is not None:
            deg[a[0]] += 1
    order = [x for x, k in enumerate(deg) if not k]
    for x in order:
        if f[x] is not None:
            y = f[x][0]
            deg[y] -= 1
            if deg[y] == 0:
                order.append(y)
    rings = []
    for x, d in enumerate(deg):
        if d:
            ring = []
            while deg[x]:
                ring.append(x)
                deg[x] = 0
                x = f[x][0]
            rings.append(ring)
    return order, rings


def close(f, order, rings, labels):
    a = list(labels)

    def send(x):
        if f[x] is not None:
            y, w = f[x]
            v = a[x] + w
            if v < a[y]:
                a[y] = v

    for x in order:
        send(x)
    for ring in rings:
        for _ in range(2):
            for x in ring:
                send(x)
    return a


def greater(a, b):
    """Maximum of two thresholds a[0]-a[1], with None denoting -infinity."""
    if a is None:
        return b
    if b is None or b[0]+a[1] < a[0]+b[1]:
        return a
    return b


def prefer(adj, d):
    f = [None]*len(adj)
    for x, row in enumerate(adj):
        if d[x] is None:
            continue
        best = None
        for e in row:
            y, w = e
            cand = d[y], w
            if greater(best, cand) is cand:
                f[x] = e
                best = cand
    return f


def thresholds(adj, d, f):
    result = [None]*len(adj)
    for x, row in enumerate(adj):
        if d[x] is None:
            continue
        a = None
        for e in row:
            if e != f[x]:
                y, w = e
                a = greater(a, (d[y], w))
        if a is not None:
            result[x] = (d[x], 0) if d[x]+a[1] < a[0] else a
    return result


def partitions(f, order, rings, stats):
    """Each part lists a possible uncut ring and reverse-ordered in-trees."""
    n = len(f)
    b = stats.bound
    mass = [1]*n
    stop = [False]*n
    for x in order:
        if mass[x] >= b:
            stop[x] = True
        elif f[x] is not None:
            mass[f[x][0]] += mass[x]
    for ring in rings:
        total = 0
        for x in ring:
            total += mass[x]
            if total >= b:
                stop[x] = True
                total = 0
    stats.static = [x for x in range(n) if stop[x]]
    assert b*len(stats.static) <= n
    parts = []
    owner = [-1]*n

    def assign(x):
        if stop[x]:
            return
        y = f[x][0] if f[x] is not None else None
        if y is None or stop[y]:
            owner[x] = len(parts)
            parts.append(([], []))
        else:
            assert owner[y] >= 0
            owner[x] = owner[y]
        parts[owner[x]][1].append(x)

    for ring in rings:
        k = next((i for i, x in enumerate(ring) if stop[x]), None)
        if k is None:
            for x in ring:
                owner[x] = len(parts)
            parts.append((ring, []))
        else:
            for j in range(1, len(ring)):
                assign(ring[k-j])
    for x in reversed(order):
        assign(x)
    stats.parts = [len(c)+len(r) for c, r in parts]
    assert sum(stats.parts)+len(stats.static) == n
    # One cycle piece may wrap around the start of the scan.
    assert all(0 < k < 2*b for k in stats.parts)
    return parts, owner, stop


def fires(a, t):
    return a is not None and t+a[1] < a[0]


def shortest(n, edges, seeds, upper=None, block=None, tighten=True):
    """An optional preliminary closure tightens the test while keeping f fixed."""
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        assert w >= 0
        if x != y:
            adj[x].append((y, w))
    u = initial(adj, seeds) if upper is None else list(upper)
    f = prefer(adj, u)
    order, rings = decompose(f)
    d = close(f, order, rings, u) if tighten else u
    test = thresholds(adj, d, f)
    b = n.bit_length() if block is None else block
    assert b >= 1
    stats = Work(b)
    parts, owner, stop = partitions(f, order, rings, stats)
    cap, jump = [None]*n, [None]*n

    def refresh(x):
        cap[x], jump[x] = None, None
        if stop[x]:
            jump[x] = (x, 0)
            return
        cap[x] = test[x]
        if f[x] is not None:
            y, w = f[x]
            if cap[y] is not None:
                a, c = cap[y]
                cap[x] = greater(cap[x], (a, c+w))
            if jump[y] is not None:
                v, c = jump[y]
                jump[x] = v, c+w

    def build(i):
        ring, trees = parts[i]
        # Clear stale values even for newly cut cycles.
        for x in ring:
            cap[x], jump[x] = None, None
        for _ in range(2):
            for x in reversed(ring):
                refresh(x)
        for x in trees:
            refresh(x)

    for x in stats.static:
        refresh(x)
    for i in range(len(parts)):
        build(i)

    pq = FibHeap(n)
    record = [None]*n
    sends = list(d)

    def route(x, t):
        stats.calls += 1
        if t < sends[x]:
            sends[x] = t
        if fires(cap[x], t):
            i = owner[x]
            assert i >= 0
            while not fires(test[x], t):
                assert not stop[x] and f[x] is not None
                x, w = f[x]
                t = t+w
                stats.visits += 1
            assert not stop[x] and owner[x] == i
            stop[x] = True
            stats.installed.append(x)
            stats.rebuilt += stats.parts[i]
            build(i)
        elif jump[x] is not None:
            x, w = jump[x]
            t = t+w
        else:
            return
        if record[x] is None or t < record[x]:
            assert record[x] is None or pq.handle[x] is not None
            record[x] = t
            pq.offer(x, t)

    # Aggregating all initial row offers at their heads saves route calls.
    for x, t in enumerate(d):
        if t is not None:
            for y, w in adj[x]:
                if t+w < sends[y]:
                    sends[y] = t+w
    for x, t in enumerate(sends):
        if t is not None:
            route(x, t)
    while pq:
        t, x = pq.pop()
        assert record[x] == t
        stats.popped.append((x, t))
        if t < d[x]:
            for y, w in adj[x]:
                route(y, t+w)
    return close(f, order, rings, sends), stats
