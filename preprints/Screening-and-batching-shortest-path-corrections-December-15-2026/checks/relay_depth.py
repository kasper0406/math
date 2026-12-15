"""Exact minimum number of explicit rail changes with a fixed return price.

The two rails point in opposite directions. Each new position is offered once.
A call to schedule plans batches by integer operations only.
"""
from fractions import Fraction
from random import Random

from branch_check import oracle
from relay_family import rails
from relay_waves import place, rows, spread, work


def lower(k, b):
    """Maximize (2+t)k-credit(t) until the level capacity covers k."""
    if k < 0 or b < 1:
        raise ValueError("Invalid sizes")
    before = now = t = 0
    while True:
        after = b*(t+1) + 2*now + (b-1)*before
        if after-now >= k:
            return (t+2)*k-now
        before, now = now, after
        t += 1


def schedule(k, b):
    """Fill nodes in nondecreasing weighted depth, then number in-order."""
    if k < 0 or b < 1:
        raise ValueError("Invalid sizes")
    if k == 0:
        return []
    root = []
    level, waiting = [root], []
    remaining = k
    nodes = []
    while remaining:
        later = []
        for v in level:
            r = min(b, remaining)
            v.extend([] for _ in range(r+1))
            nodes.append(v)
            remaining -= r
            if remaining == 0:
                break
            waiting.extend((v[0], v[-1]))
            later.extend(v[1:-1])
        level, waiting = waiting, later

    def assign(v, first):
        if not v:
            return first
        ids = []
        first = assign(v[0], first)
        for child in v[1:]:
            ids.append(first)
            first = assign(child, first+1)
        v[:] = ids
        return first

    end = assign(root, 0)
    assert end == k
    return nodes


def instance(h, offsets=None):
    (n, e, p), left, right = rails(h)
    ids = [x for x, z in enumerate(p) if z is not None]
    offers = list(zip(ids, offsets)) if offsets is not None else [(x, p[x]) for x in ids]
    initial = [None]*n
    initial[0] = 0  # fixed return, already propagated before the first batch
    return n, e, initial, offers, left+right


def optimum(data):
    """Subset dynamic program. Use fresh heap distances after each subset.
    The DP allows a single batch to touch arbitrarily many existing gaps.
    """
    n, e, p, offers, rail = data
    k = len(offers)
    answers = []
    costs = []
    for mask in range(1 << k):
        a = p[:]
        for j, (x, t) in enumerate(offers):
            if mask & (1 << j):
                a[x] = t
        d = oracle(n, e, a)
        answers.append([d[x] for x in rail])
        if not mask:
            costs.append([0]*(k+1))
            continue
        best = [None]*(k+1)
        sub = mask
        while sub:
            old = mask ^ sub
            changes = sum(x != y for x, y in zip(answers[old], answers[mask]))
            for b in range(sub.bit_count(), k+1):
                value = costs[old][b]+changes
                if best[b] is None or value < best[b]:
                    best[b] = value
            sub = (sub-1) & mask
        costs.append(best)
    return costs[-1][1:]


def run(data, b):
    n, e, p, offers, rail = data
    k = len(offers)
    groups = schedule(k, b)
    assert sorted(i for group in groups for i in group) == list(range(k))
    g, a = rows(n, e)
    d = oracle(n, e, p)
    st = work(n)
    for group in groups:
        assert 1 <= len(group) <= b
        batch = [offers[i] for i in group]
        spread(g, d, a, *place(batch, a, st), st)
    for x, t in offers:
        p[x] = t
    assert d == oracle(n, e, p)
    result = sum(st.visits[x] for x in rail)
    assert result == lower(k, b)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(8601)
    count = 0
    for h in range(4):
        k = 1 << h
        for i in range(10):
            offsets = [Fraction(rng.randrange(16), 16) for _ in range(k)] if i else [0]*k
            best = optimum(instance(h, offsets))
            for b in range(1, k+1):
                assert run(instance(h, offsets), b) == best[b-1]
                count += 1
    print("Capacities and profiles checked against all ordered partitions by DP", count)
    for b in (1, 2, 4, 8, 16, 64, 512):
        print("Anchored positions, capacity, optimal changes", 512, b, run(instance(9), b))
