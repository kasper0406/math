"""First visits and a reverse finish sweep for general nonnegative prices."""
from dataclasses import dataclass
from clock_queues import FibHeap
from delayed_rows import tree


@dataclass
class Work:
    roots: int = 0
    claimed: int = 0
    meetings: int = 0
    back: int = 0
    pops: int = 0
    links: int = 0


def violations(g, u):
    q = [None]*len(g)
    for x, row in enumerate(g):
        if u[x] is not None:
            for y, w in row:
                t = u[x]+w
                if t < u[y] and (q[y] is None or t < q[y]):
                    q[y] = t
    return q


def order(g, u, q, stats):
    """Freeze first prices, even when a later arrival is cheaper."""
    first = [None]*len(g)
    active = [False]*len(g)
    finish = []
    for r, t in enumerate(q):
        if t is None or first[r] is not None:
            continue
        stats.roots += 1
        first[r] = t
        active[r] = True
        stack = [(r, iter(g[r]))]
        while stack:
            x, cursor = stack[-1]
            edge = next(cursor, None)
            if edge is None:
                active[x] = False
                finish.append(x)
                stack.pop()
                continue
            y, w = edge
            z = first[x]+w
            if z >= u[y]:
                continue
            if first[y] is not None:
                stats.meetings += 1
                stats.back += int(active[y])
                continue
            first[y] = z
            active[y] = True
            stack.append((y, iter(g[y])))
    stats.claimed = len(finish)
    line = finish[::-1]
    line.extend(i for i, t in enumerate(first) if t is None)
    rank = [None]*len(g)
    for i, x in enumerate(line):
        rank[x] = i
    return line, rank, first


def solve(n, edges, seeds, initial=None, audit=None):
    """Optional initial vector must consist of walk prices covering the seeds."""
    g = [[] for _ in range(n)]
    for x, y, w in edges:
        if w < 0:
            raise ValueError("Negative length")
        g[x].append((y, w))
    u = tree(g, seeds) if initial is None else list(initial)
    q = violations(g, u)
    stats = Work()
    line, rank, first = order(g, u, q, stats)
    d = [z if z is not None else old for old, z in zip(u, q)]
    for x in line:
        if d[x] != u[x]:
            for y, w in g[x]:
                if rank[x] < rank[y] and d[x]+w < d[y]:
                    d[y] = d[x]+w
    if audit is not None:
        audit(u, q, rank, first, d[:])
    heap = FibHeap(n)
    for x, t in enumerate(violations(g, d)):
        if t is not None:
            d[x] = t
            heap.offer(x, t)
    while heap:
        t, x = heap.pop()
        stats.pops += 1
        assert t == d[x]
        for y, w in g[x]:
            if t+w < d[y]:
                d[y] = t+w
                heap.offer(y, d[y])
    stats.links = heap.links
    return d, stats
