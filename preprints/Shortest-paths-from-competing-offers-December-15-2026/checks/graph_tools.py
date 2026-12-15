"""Strong components and an independent distance oracle."""
import heapq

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
