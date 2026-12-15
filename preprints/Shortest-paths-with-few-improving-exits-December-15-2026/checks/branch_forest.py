"""Acyclic undirected support for free arcs, arbitrary directed remaining arcs.

links contains (x,y,weight_xy,weight_yx), once per undirected forest link.
None denotes an absent orientation. other contains ordinary (x,y,weight)
arcs. Give each nonforest undirected edge in both directions. Costs need
only comparison and addition. All vertices must be reachable for this
routine. First remove unreachable vertices by graph traversal.
"""
from dataclasses import dataclass, field

from branch_walk import fires, greater, initial, FibHeap


@dataclass
class Work:
    bound: int
    static: list = field(default_factory=list)
    installed: list = field(default_factory=list)
    extra: list = field(default_factory=list)
    popped: list = field(default_factory=list)
    replayed: list = field(default_factory=list)
    calls: int = 0
    rebuilt: int = 0


def forest(n, links):
    tree = [[] for _ in range(n)]
    for x, y, a, b in links:
        tree[x].append((y, a, b))
        tree[y].append((x, b, a))
    return tree


def divide(tree, nodes, stop, left):
    """Parent-before-child records and all edges to existing stops."""
    for x in nodes:
        left[x] = not stop[x]
    for root in nodes:
        if not left[root]:
            continue
        left[root] = False
        order = [(root, None, None, None)]
        ends = []
        for x, p, _, _ in order:
            for y, a, b in tree[x]:
                if p == y:
                    continue
                if stop[y]:
                    ends.append((x, y, a))
                else:
                    assert left[y], "free support must be a forest"
                    left[y] = False
                    order.append((y, x, b, a))
        yield order, ends


def separators(n, parts, block):
    mass, ports, out = [1]*n, [0]*n, [False]*n
    for order, _ in parts:
        for x, p, _, _ in reversed(order):
            out[x] = mass[x] >= block or ports[x] >= 2
            if p is not None:
                if out[x]:
                    ports[p] += 1
                else:
                    mass[p] += mass[x]
                    ports[p] += ports[x]
    return out


def send(a, w, cap):
    if a is None or w is None:
        return None
    if cap:
        return a[0], a[1]+w, a[2]
    return a+w


def update(values, x, t, cap):
    if t is None:
        return
    a = values[x]
    if cap:
        values[x] = greater(a, t)
    elif a is None or t < a:
        values[x] = t


def sweep(order, values, reverse=False, cap=False):
    """Either direction, one bottom-up and one top-down relaxation."""
    for x, p, up, down in reversed(order):
        if p is not None:
            update(values, p, send(values[x], down if reverse else up, cap), cap)
    for x, p, up, down in order:
        if p is not None:
            update(values, x, send(values[p], up if reverse else down, cap), cap)


def middle(order, ends, total):
    """The unique branching vertex for three exits, counting multiplicity."""
    for x, _, _, _ in order:
        total[x] = 0
    for x, _, _ in ends:
        total[x] += 1
    for x, p, _, _ in reversed(order):
        if total[x] >= 2:
            return x
        total[p] += total[x]
    raise AssertionError("missing median")


def shortest(n, links, other, seeds, upper=None, block=None, tighten=True):
    tree = forest(n, links)
    adj, outside = [[] for _ in range(n)], [[] for _ in range(n)]
    for x, row in enumerate(tree):
        for y, w, _ in row:
            if w is not None:
                assert w >= 0
                adj[x].append((y, w))
    for x, y, w in other:
        assert w >= 0
        adj[x].append((y, w))
        outside[x].append((y, w))
    d = initial(adj, seeds) if upper is None else list(upper)
    assert all(t is not None for t in d)
    b = n.bit_length() if block is None else block
    assert b > 0
    stats = Work(b)
    left, cost, value = [False]*n, [None]*n, [None]*n
    whole = list(divide(tree, range(n), [False]*n, left))
    if tighten:
        for order, _ in whole:
            sweep(order, d)
    stop = separators(n, whole, b)
    stats.static = [x for x in range(n) if stop[x]]
    assert b*len(stats.static) <= 2*n
    test = [None]*n
    for x, row in enumerate(outside):
        a = None
        for y, w in row:
            a = greater(a, (d[y], w, x))
        if a is not None:
            test[x] = (d[x], 0, x) if d[x]+a[1] < a[0] else a
    owner, cap, jump = [None]*n, [None]*n, [None]*n

    def prepare(order, ends):
        assert len(ends) <= 2 and len(order) < b
        for x, _, _, _ in order:
            owner[x], cap[x], jump[x] = order, test[x], []
        sweep(order, cap, True, True)
        for last, port, w in ends:
            if w is None:
                continue
            for x, _, _, _ in order:
                cost[x] = None
            cost[last] = w
            sweep(order, cost, True)
            for x, _, _, _ in order:
                if cost[x] is not None:
                    jump[x].append((port, cost[x]))

    for part in divide(tree, range(n), stop, left):
        prepare(*part)

    pq, record = FibHeap(n), [None]*n
    sends = list(d)

    def offer(x, t):
        assert stop[x]
        if record[x] is None or t < record[x]:
            assert record[x] is None or pq.handle[x] is not None
            record[x] = t
            pq.offer(x, t)

    def install(x):
        order = owner[x]
        nodes = [u for u, _, _, _ in order]
        stats.rebuilt += len(order)
        for v in nodes:
            value[v] = sends[v]
        sweep(order, value)
        assert not stop[x] and fires(test[x], value[x])
        stats.installed.append(x)
        stop[x] = True
        fresh = [x]
        for piece, ends in divide(tree, nodes, stop, left):
            if len(ends) > 2:
                assert len(ends) == 3 and len(fresh) == 1
                v = middle(piece, ends, cost)
                stats.extra.append(v)
                stop[v] = True
                fresh.append(v)
        for v in fresh:
            owner[v] = None
            offer(v, value[v])
            stats.replayed.append((v, value[v]))
        for part in divide(tree, nodes, stop, left):
            prepare(*part)

    def route(x, t):
        stats.calls += 1
        if t < sends[x]:
            sends[x] = t
        while not stop[x] and fires(cap[x], t):
            install(cap[x][2])
        if stop[x]:
            offer(x, t)
        else:
            for y, w in jump[x]:
                offer(y, t+w)

    for x, t in enumerate(d):
        for y, w in adj[x]:
            if t+w < sends[y]:
                sends[y] = t+w
    for x, t in enumerate(sends):
        route(x, t)
    while pq:
        t, x = pq.pop()
        assert record[x] == t
        stats.popped.append((x, t))
        if t < d[x]:
            for y, w in adj[x]:
                route(y, t+w)
    for order, _ in whole:
        sweep(order, sends)
    return sends, stats
