"""Two linear-size reductions. The supplied oracles need not be fast to test them."""
from walk_windows import components, endpoints, four, put_min, split


def one_via_two(n, edges, seeds, two):
    """Recover all seeded distances by one two-range single-source call.

    two(vertex_count, arcs) returns distances from vertex zero.
    """
    if not edges:
        return list(seeds)
    a = max(w for _, _, w in edges)
    lo = min(w for _, _, w in edges)
    if lo <= 0 or a > lo+lo:
        raise ValueError("Expected one positive range")
    H = a+a+a
    augmented = []
    g = [[] for _ in range(n)]
    for c in seeds:
        if c is not None:
            H += c
    for v, c in enumerate(seeds):
        if c is not None:
            augmented.append((0, v+1, H+c))
    for u, v, w in edges:
        augmented.append((u+1, v+1, w))
        g[u].append((v, w))
    shifted = two(n+1, augmented)[1:]
    out = [None]*n
    queue = []
    for v, c in enumerate(seeds):
        if c is not None and shifted[v] == H+c:
            out[v] = c
            queue.append(v)
    for u in queue:
        for v, w in g[u]:
            if out[v] is None and shifted[u]+w == shifted[v]:
                out[v] = out[u]+w
                queue.append(v)
    assert [None if x is None else H+x for x in out] == shifted
    return out


def by_components(n, edges, seeds, one):
    """Invoke the one-range oracle only on strongly connected instances."""
    label = components(n, edges)
    members = {}
    g = [[] for _ in range(n)]
    for v, c in enumerate(label):
        members.setdefault(c, []).append(v)
    deg = dict.fromkeys(members, 0)
    for x, y, w in edges:
        g[x].append((y, w))
        if label[x] != label[y]:
            deg[label[y]] += 1
    order = [c for c in deg if deg[c] == 0]
    d = list(seeds)
    for c in order:
        block = members[c]
        index = {x: j for j, x in enumerate(block)}
        local = [(index[x], index[y], w) for x in block for y, w in g[x] if y in index]
        start = [d[x] for x in block]
        if len(block) > 1 and any(z is not None for z in start):
            ans = one(len(block), local, start)
            for x in block:
                d[x] = ans[index[x]]
        for x in block:
            for y, w in g[x]:
                h = label[y]
                if h == c:
                    continue
                deg[h] -= 1
                if not deg[h]:
                    order.append(h)
                if d[x] is not None and (d[y] is None or d[x]+w < d[y]):
                    d[y] = d[x]+w
    assert len(order) == len(members)
    return d


def two_via_one(n, edges, one):
    """Single-source distances via a seeded, one-range SCC oracle.

    Return the answer and total vertex and edge counts of the regions,
    before the additional split into SCCs.
    """
    anchors, groups = split(n, edges)
    if anchors is None or len(anchors) > 2:
        raise ValueError("Expected at most two positive ranges")
    seeds = [0]+[None]*(n-1)
    if len(anchors) < 2:
        return by_components(n, edges, seeds, one), n, len(edges)
    a, p = anchors
    g, light = [[] for _ in range(n)], [[] for _ in range(n)]
    for u, v, w in edges:
        g[u].append((v, w))
    for u, v, w in groups[0]:
        light[u].append((v, w))
    ends = endpoints(0, None, p, n)
    slots = [[] for _ in ends]
    slots[0].append((0, 0))
    out = [None]*n
    vertices = arcs = 0
    for i, offers in enumerate(slots):
        pending = {}
        for v, c in offers:
            if out[v] is None:
                put_min(pending, v, c)
        if not pending:
            continue
        queue = list(pending)
        depth = dict.fromkeys(queue, 0)
        for u in queue:
            if depth[u] >= p:
                continue
            for v, _ in light[u]:
                if out[v] is None and v not in depth:
                    queue.append(v)
                    depth[v] = depth[u]+a
        idx = {x: j for j, x in enumerate(queue)}
        sub = [(idx[u], idx[v], w) for u in queue for v, w in light[u] if v in idx]
        vertices += len(queue)
        arcs += len(sub)
        labels = by_components(len(queue), sub, [pending.get(x) for x in queue], one)
        fresh = []
        for u, z in zip(queue, labels):
            if z is not None and four(z) < ends[i]:
                out[u] = z
                fresh.append(u)
        for u in fresh:
            for v, w in g[u]:
                if out[v] is not None:
                    continue
                z = out[u]+w
                t = four(z)
                assert t >= ends[i]
                j = i+1
                while j < len(ends) and t >= ends[j]:
                    j += 1
                assert j < len(ends) and j <= i+5
                slots[j].append((v, z))
    assert vertices <= 14*n and arcs <= 14*len(edges)
    return out, vertices, arcs
