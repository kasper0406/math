"""Check the cutoff argument on the undirected ladder with either insertion order."""
from functools import lru_cache
from itertools import permutations, product
from random import Random

from queue_check import check_metric
from queue_relay import build


def explore(r, h, k, order, rng=None):
    graph, exact = build(r, h, order)
    adj = [[] for _ in graph]
    for v, edges in enumerate(graph):
        for u, weight in edges:
            if u:
                adj[v].append((u, weight))
                adj[u].append((v, weight))
    check_metric(adj, [exact[1:]])
    d, w = 2*h, 2*h+1
    assert sum(map(len, adj)) == 2*r*(3*w-1)
    def x(i, j):
        return 1+2*i*w+j
    def y(i, j):
        return x(i, j)+w

    labels = [float('inf')] * len(adj)
    labels[0] = 0
    q = [x(i, d) for i in range(r)]
    if rng:
        rng.shuffle(q)
    for u in q:
        labels[u] = 1
    transitions = provisional = cutoffs = 0

    @lru_cache(None)
    def visit(q, labels, g, gaps, pending):
        nonlocal transitions, provisional, cutoffs
        before = -1 not in g
        if before:
            assert sum(a > 0 for a in g) > k
        else:
            assert g.count(-1) == k and max(g) == 0
        for i in range(r):
            a = g[i]
            if a == -1:
                continue
            if a:
                relay = x(i, a-1)
                assert relay in q and labels[relay] == exact[relay]
                assert all(labels[x(i, j)] == float('inf') for j in range(a-1))
                assert all(labels[y(i, j)] == float('inf') for j in range(a-1))
                u = y(i, a-1)
                if labels[u] != float('inf'):
                    provisional += 1
                    assert labels[u] > exact[u]+a-1
                    assert u in q and q.index(relay) < q.index(u)
                    assert a <= d and y(i, a) not in q
            for j in range(a, w):
                v = y(i, j)
                assert labels[v] == exact[v]+gaps[i][j]
                assert (v in q) == bool(pending[i] & (1 << j))
                if j < d and v in q and v+1 in q:
                    assert q.index(v+1) < q.index(v)
        if not q:
            assert tuple(labels) == exact
            return 1
        choices = [v for v in q if v == q[0] or sum(labels[u] < labels[v] for u in q) < k]
        if rng:
            choices = [rng.choice(choices)]
        count = 0
        for v in choices:
            i, off = divmod(v-1, 2*w)
            a = g[i]
            new, append = list(labels), []
            for u, weight in adj[v]:
                if labels[v]+weight < labels[u]:
                    new[u] = labels[v]+weight
                    if u not in q:
                        append.append(u)
            gates, nz, masks = list(g), list(gaps), list(pending)
            if a != -1:
                if off < w:
                    assert off == a-1
                    gates[i] -= 1
                    if sum(b > 0 for b in gates) == k:
                        cutoffs += 1
                        gates = [-1 if b else 0 for b in gates]
                else:
                    j = off-w
                    assert j >= a
                    if a:
                        assert v == q[0]
                    masks[i] ^= 1 << j
                    if j < d:
                        assert gaps[i][j] < gaps[i][j+1]
                        z = list(gaps[i])
                        z[j+1] = z[j]
                        nz[i] = tuple(z)
                        masks[i] |= 1 << (j+1)
                        if v+1 in q:
                            assert sum(labels[u] < labels[v] for u in q) < k
            fixed = tuple(u for u in q if u != v)
            orders = list(permutations(append))
            if rng:
                orders = [rng.choice(orders)]
            for tail in orders:
                transitions += 1
                count += visit(fixed+tail, tuple(new), tuple(gates), tuple(nz), tuple(masks))
        return count
    amount = visit(tuple(q), tuple(labels), (w,)*r, (tuple(range(w)),)*r, ((1 << w)-1,)*r)
    return amount, visit.cache_info().currsize, transitions, provisional, cutoffs


def arbitrary(r, h, k, order, rng):
    """Independently project a full physical run, including speculative scans."""
    graph, exact = build(r, h, order)
    adj = [[] for _ in graph]
    for v, edges in enumerate(graph):
        for u, weight in edges:
            if u:
                adj[v].append((u, weight))
                adj[u].append((v, weight))
    d, w = 2*h, 2*h+1
    def vertex(i, j, b):
        return 1+(2*i+b)*w+j
    q = [vertex(i, d, 0) for i in range(r)]
    rng.shuffle(q)
    labels = [float('inf')] * len(adj)
    labels[0] = 0
    for v in q:
        labels[v] = 1
    trace, updates, jumps = [], 0, 0
    while q:
        v = rng.choice(q) if rng.random() < 0.8 else q[0]
        ranked = sum(labels[u] < labels[v] for u in q) >= k
        jump = ranked and q[0] != v
        i, off = divmod(v-1, 2*w)
        trace.append((i, off, jump, labels[v], frozenset(q)))
        jumps += jump
        q.remove(v)
        rng.shuffle(adj[v])
        for u, weight in adj[v]:
            if labels[v]+weight < labels[u]:
                updates += 1
                labels[u] = labels[v]+weight
                if u not in q:
                    q.append(u)
    assert tuple(labels) == exact
    # Ignore all numerical data in choosing which rows to drop.
    gate = [w]*r
    bad, last = set(), set()
    for i, off, jump, _, _ in trace:
        if off == gate[i]-1:
            gate[i] -= 1
            if sum(g > 0 for g in gate) == k:
                last = {a for a in range(r) if gate[a]}
        elif not last and off >= w and off-w < gate[i] and i not in bad:
            assert jump
            bad.add(i)
    assert not any(gate) and len(last) == k
    skip = bad | last
    gate = [w]*r
    gaps = [list(range(w)) for _ in range(r)]
    pending = [set(range(w)) for _ in range(r)]
    cost = 2*h*(h+1)*len(skip)
    for i, off, jump, value, q0 in trace:
        if i in skip:
            continue
        if off < w:
            assert off == gate[i]-1
            gate[i] -= 1
            continue
        j = off-w
        assert gate[i] <= j and j in pending[i]
        assert value == exact[vertex(i, j, 1)] + gaps[i][j]
        reps = 0
        for a in range(r):
            if a in skip:
                continue
            if gate[a]:
                u = vertex(a, gate[a]-1, 0)
            elif pending[a]:
                z = min(pending[a])
                assert gaps[a][z] == 0
                u = vertex(a, z, 1)
            else:
                continue
            assert u in q0
            reps += exact[u] < value
        pending[i].remove(j)
        if j < d:
            cost += 1
            if j+1 in pending[i] and reps >= k:
                assert jump
                cost += h
            pending[i].add(j+1)
            gaps[i][j+1] = gaps[i][j]
    assert all(not pending[i] for i in range(r) if i not in skip)
    assert cost <= updates + 2*h*(h+1)*(jumps+k)
    return len(bad-last)


def main():
    counts = [0]*5
    cases = 0
    for r, h, k in [(2, 1, 1), (3, 1, 1)]:
        for order in product(permutations(range(r)), repeat=h):
            counts = [a+b for a, b in zip(counts, explore(r, h, k, order))]
            cases += 1
    assert all(counts)
    print(f"Undirected: {cases} cases, {counts[0]} schedules, {counts[1]} states, "
          f"{counts[2]} transitions, {counts[3]} provisional records, {counts[4]} cutoffs")
    rng = Random(151226)
    tests = 0
    for r, h in [(3, 3), (6, 4), (9, 3)]:
        for k in range(1, r):
            for _ in range(15):
                order = [rng.sample(range(r), r) for _ in range(h)]
                assert explore(r, h, k, order, rng)[0] == 1
                tests += 1
    print(f"Undirected: {tests} seeded schedules matched Dijkstra")
    spoil = 0
    for _ in range(600):
        r, h = rng.randrange(3, 10), rng.randrange(1, 6)
        order = [rng.sample(range(r), r) for _ in range(h)]
        spoil += arbitrary(r, h, rng.randrange(1, r), order, rng)
    assert spoil > 0
    print(f"Undirected: 600 arbitrary projections, {spoil} additional rows removed")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    main()
