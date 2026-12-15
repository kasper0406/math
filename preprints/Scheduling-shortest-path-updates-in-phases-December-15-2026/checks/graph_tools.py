"""An independent distance oracle."""
import heapq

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
