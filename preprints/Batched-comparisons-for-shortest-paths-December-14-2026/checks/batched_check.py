"""Small exact regression tests for affine batch lower and upper bounds. No dependencies."""
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import product
from random import Random

rng = Random(7654123)


def dijkstra(vertices, edges, source):
    out = {v: [] for v in vertices}
    for (u, v), w in edges.items():
        out[u].append((v, w))
    dist = {source: 0}
    queue = [(0, source)]
    while queue:
        length, u = heappop(queue)
        if length == dist[u]:
            for v, w in out[u]:
                new = length + w
                if v not in dist or new < dist[v]:
                    dist[v] = new
                    heappush(queue, (new, v))
    return dist


def expression(b, r, costs):
    for _ in range(r):
        costs = [sum(min(costs[i+j:i+j+2]) for j in range(0, 2*b, 2))
                 for i in range(0, len(costs), 2*b)]
    assert len(costs) == 2
    return min(costs)


def network(b, r):
    edges = [(0, 1)] * 2
    n = 2
    for _ in range(r):
        new = []
        for u, v in edges:
            path = [u, *range(n, n+b-1), v]
            n += b-1
            for step in zip(path, path[1:]):
                new.extend([step, step])
        edges = new
    assert len(edges) == 2*(2*b)**r
    return n, edges


def split(n, edges, x):
    m = len(edges)
    directed = {}
    for j, (u, v) in enumerate(edges):
        offset = F(j+1, 100*(m+1))
        directed[u, n+j] = 1 - offset + x[j]
        directed[n+j, v] = 1 + offset
    assert len(directed) == 2*m
    undirected = directed | {(v, u): w for (u, v), w in directed.items()}
    assert len(undirected) == 4*m
    assert len(set(directed.values())) == 2*m
    assert all(abs(w-1) < F(1, 100) for w in directed.values())
    return directed, undirected


def check_graphs():
    count = 0
    for b, r in [(1, 0), (1, 3), (2, 1), (2, 2), (3, 2), (3, 3), (5, 2), (64, 1)]:
        n, edges = network(b, r)
        m = len(edges)
        ref, _ = split(n, edges, [0]*m)
        for rep in range(15):
            x = [F(rng.randint(-5, 5) if rep else 0, 2000*(m+1)) for _ in edges]
            directed, undirected = split(n, edges, x)
            assert sorted(directed, key=directed.get) == sorted(ref, key=ref.get)
            expected = 2*b**r + expression(b, r, x)
            for graph in (directed, undirected):
                assert dijkstra(range(n+m), graph, 0)[1] == expected
                count += 1
    return count


def check_planes():
    # A probe vanishes on the selected kernel iff its offset is zero and
    # each row is proportional to its selector, with multipliers summing to zero.
    count = 0
    b = 2
    choices = list(product(range(2), repeat=b))
    for coeff in product((-1, 0, 1), repeat=4*b):
        if not any(coeff):
            continue
        hits = []
        for selectors in product(choices, repeat=2):
            def zero_on_row(e):
                s = selectors[e]
                return (all(coeff[2*b*e + 2*i + 1-t] == 0 for i, t in enumerate(s))
                        and len({coeff[2*b*e + 2*i + t] for i, t in enumerate(s)}) == 1)
            if (all(zero_on_row(e) for e in range(2)) and
                    sum(coeff[2*b*e + selectors[e][0]] for e in range(2)) == 0):
                hits.append(selectors)
        assert len(hits)*4**b <= len(choices)**2
        count += 1
    return count


def check_steps():
    # Select a center in each kernel and check the right inverse exactly.
    count = 0
    for b in range(1, 7):
        for s in product(range(2), repeat=b):
            for _ in range(4):
                z = [rng.randint(-10, 10) for _ in range(b-1)]
                c = rng.randint(-7, 7)
                z.append(c - sum(z))
                y = F(rng.randint(-10, 10), 3)
                row = [[z[i] + int(t != s[i]) + y * (i == 0) for t in (0, 1)]
                       for i in range(b)]
                assert sum(map(min, row)) == y + c
                count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    print(f"Affine batches: {check_graphs()} exact graph distances, "
          f"{check_planes()} planes, {check_steps()} affine sections")
