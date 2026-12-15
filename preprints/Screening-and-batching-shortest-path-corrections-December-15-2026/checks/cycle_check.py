from heapq import heappop, heappush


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
