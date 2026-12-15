"""Strong components and an independent distance oracle."""
import heapq
from bisect import bisect_left, bisect_right

def components(n, edges):
    """Strong components via two iterative depth-first traversals."""
    adj, rev = [[] for _ in range(n)], [[] for _ in range(n)]
    for x, y, _ in edges:
        adj[x].append(y)
        rev[y].append(x)
    order, seen = [], [False]*n
    for v in range(n):
        if seen[v]:
            continue
        seen[v] = True
        stack = [v]
        while stack:
            x = stack[-1]
            if not adj[x]:
                order.append(stack.pop())
            else:
                y = adj[x].pop()
                if not seen[y]:
                    seen[y] = True
                    stack.append(y)
    comp = [-1]*n
    for v in reversed(order):
        if comp[v] >= 0:
            continue
        comp[v] = v
        todo = [v]
        for x in todo:
            for y in rev[x]:
                if comp[y] < 0:
                    comp[y] = v
                    todo.append(y)
    return comp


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


def four(x):
    y = x+x
    return y+y


def split(n, edges):
    """Cover by [a/2,2a] using pairwise more-than-doubled anchors."""
    if edges:
        lo = min(w for _, _, w in edges)
        if lo <= 0:
            raise ValueError("Positive lengths required")
        p = min((w for _, _, w in edges if lo+lo < w), default=None)
        if p is None:
            return [lo], [edges]
        if all(w <= p+p for _, _, w in edges):
            return [lo, p], [[e for e in edges if e[2] <= lo+lo],
                             [e for e in edges if lo+lo < e[2]]]
    anchors = []
    for _, _, w in edges:
        if w <= 0:
            raise ValueError("Positive lengths required")
        p = bisect_left(anchors, w)
        if p > 0 and w <= anchors[p-1]+anchors[p-1]:
            continue
        if p < len(anchors) and anchors[p] <= w+w:
            continue
        anchors.insert(p, w)
        if len(anchors) > n:
            return None, None
    groups = [[] for _ in anchors]
    for u, v, w in edges:
        j = bisect_right(anchors, w+w)-1
        assert anchors[j] <= w+w and w <= anchors[j]+anchors[j]
        groups[j].append((u, v, w))
    return anchors, groups


def endpoints(minimum, limit, a, length):
    """Generate right endpoints only. The first interval can start at limit-a."""
    x = four(minimum)
    ends = []
    # In a closed walk all vertices have offers at most 8a*length later.
    for _ in range(4*length+2):
        if limit is None or x+a+a+a <= limit:
            x = x+a+a
            ends.append(x)
        else:
            if x+a+a < limit:
                ends.append(x+a)
            ends.append(limit)
            break
    return ends


def put_min(table, v, cost):
    if v not in table or cost < table[v]:
        table[v] = cost


def record(g, active, values, steps, limit):
    """Exact capped distances on a strongly connected block.

    values[x] is None or (cost, index of its unit cell). Cell boundaries
    are steps. A shortest path from the minimum costs at most 2(s-1)
    units inside an s-vertex block. No unaligned costs enter this routine.
    """
    inside = set(active)
    first = min((values[x][1] for x in active if values[x] is not None), default=None)
    if first is None:
        return {}
    slots = [[] for _ in range(min(len(steps)-1-first, 2*len(active)))]
    for x in active:
        t = values[x]
        if t is not None and t[1]-first < len(slots):
            slots[t[1]-first].append((x, t[0]))
    out = {}
    for h, items in enumerate(slots):
        j = h+first
        batch = {}
        for x, z in items:
            if x not in out and (x not in batch or z < batch[x]):
                batch[x] = z
        for x, z in batch.items():
            out[x] = (z, j)
        for x, z in batch.items():
            for y, w in g[x]:
                if y in inside and y not in out:
                    c = z+w
                    if c < limit:
                        p = advance(steps, j, c)
                        if p-first < len(slots):
                            slots[p-first].append((y, c))
    return out


def advance(steps, j, c):
    p = j+1
    if steps[p+1] <= c:
        p += 1
    assert steps[p] <= c < steps[p+1]
    return p
