"""Enumerate legal schedules, including locally chosen FIFO queues and rank jumps."""
from functools import lru_cache
from itertools import permutations, product
from heapq import heappop, heappush


def instance(r, length, order):
    """Use increasing source offers by residue. Vertex 0 is the source."""
    def value(i, j):
        pi = order[j][i] if j < len(order) else i
        return (length+1)*((r+1)*(j+1)+pi)
    graph = [[] for _ in range(1+r*length)]
    for i in range(r):
        for j in reversed(range(length)):
            v = 1 + length*i + j
            graph[0].append((v, value(i, j) + j))
            if j+1 < length:
                graph[v].append((v+1, value(i, j+1)-value(i, j)))
            else:
                graph[v].append((0, 1))
    return graph, tuple(tuple(value(i, j) for j in range(length)) for i in range(r))


def check_metric(graph, values):
    n = len(graph)
    dist = [float('inf')] * n
    dist[0] = 0
    heap = [(0, 0)]
    while heap:
        value, x = heappop(heap)
        if value == dist[x]:
            for y, w in graph[x]:
                assert w > 0
                if value+w < dist[y]:
                    dist[y] = value+w
                    heappush(heap, (value+w, y))
    assert dist[1:] == [v for chain in values for v in chain]


def project(length, k, pivot):
    if k == length:
        return ()
    return tuple(range(pivot, k-1, -1)) + tuple(range(length-1, pivot+1, -1))


def explore(r, length, rank, order):
    graph, values = instance(r, length, order)
    check_metric(graph, values)
    transitions = 0

    @lru_cache(None)
    def visit(queues, gaps, progress, bad):
        nonlocal transitions
        if not any(map(any, gaps)):
            assert all(k >= length-1 for k in progress)
            return 0, 1
        pending = sorted((values[i][j]+gaps[i][j], i, j)
                         for i, queue in enumerate(queues) for j in queue)
        for i, k in enumerate(progress):
            if k < length:
                assert k in queues[i] and gaps[i][k] == 0
                assert all(gaps[i][j] > 0 for j in range(k+1, length))
            if not bad[i] and k < length:
                assert project(length, k, queues[i][0]) == queues[i]
        options = {(i, q[0]) for i, q in enumerate(queues) if q}
        options |= {(i, j) for _, i, j in pending[:rank]}
        best, count = 10**12, 0
        for i, j in options:
            transitions += 1
            q, g, k = list(queues[i]), list(gaps[i]), progress[i]
            free = q[0] == j
            broken = bad[i] or (j != k and not free)
            if j != k and not free:
                assert sum(h <= k for h in progress) < rank
            if j == k and not free:
                assert sum(h <= j and values[a][j] < values[i][j]
                           for a, h in enumerate(progress)) < rank
            q.remove(j)
            if j+1 < length:
                assert g[j] < g[j+1]
                g[j+1] = g[j]
                if j+1 not in q:
                    q.append(j+1)
            k1 = k + (j == k)
            if not broken:
                pivot = queues[i][0]
                next_pivot = length-1 if pivot == k else pivot-int(free)
                assert tuple(q) == project(length, k1, next_pivot)
            def updated(xs, x):
                return xs[:i] + (x,) + xs[i+1:]
            cost, amount = visit(updated(queues, tuple(q)), updated(gaps, tuple(g)),
                                 updated(progress, k1), updated(bad, broken))
            best = min(best, 1+cost)
            count += amount
        return best, count

    best, count = visit((tuple(reversed(range(length))),)*r,
                        (tuple(range(length)),)*r, (0,)*r, (False,)*r)
    return visit.cache_info().currsize, transitions, count, best


def main():
    states = edges = schedules = cases = 0
    for r, length, ranks in [(2, 4, (1, 2, 3)), (3, 3, (1, 2)), (4, 2, (1, 3))]:
        for rank in ranks:
            for order in product(permutations(range(r)), repeat=length//2):
                size, jumps, count, best = explore(r, length, rank, order)
                assert best == r*(length-1)
                states += size
                edges += jumps
                schedules += count
                cases += 1
    print(f"FIFO and rank jumps: {cases} instances, {states} states, "
          f"{edges} transitions, {schedules} schedules")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    main()
