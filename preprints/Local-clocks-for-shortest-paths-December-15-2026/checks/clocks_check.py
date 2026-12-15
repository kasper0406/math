"""Cross-check local clocks on adversarial and exhaustive exact instances."""
from itertools import product, permutations, combinations
from heapq import heappop, heappush
from random import Random
from fractions import Fraction
from clocks import clocks, hybrid, select_heads, RangeExceeded


def dijkstra(g, source=0):
    d = [None]*len(g)
    q = [(0, source)]
    while q:
        a, u = heappop(q)
        if d[u] is None:
            d[u] = a
            for v, w in g[u]:
                heappush(q, (a+w, v))
    return d


def valid(g, deleted, ratio):
    smallest = [None]*len(g)
    largest = [None]*len(g)
    for u, adj in enumerate(g):
        for v, w in adj:
            if v in deleted:
                continue
            if not w:
                return False
            for a in (u, v):
                smallest[a] = w if smallest[a] is None else min(w, smallest[a])
                largest[a] = w if largest[a] is None else max(w, largest[a])
    return all(a is None or b <= ratio*a for a, b in zip(smallest, largest))


def selection(g, brute):
    chosen, single, pairs = select_heads(g)
    assert valid(g, set(chosen), 8)
    assert set(chosen) == set(single) | {v for pair in pairs for v in pair}
    assert len(chosen) == len(single)+2*len(pairs)
    if brute:
        for i in range(len(chosen)+1):
            if any(valid(g, set(s), 2) for s in combinations(range(len(g)), i)):
                assert len(single)+len(pairs) <= i and len(chosen) <= 2*i
                break
    return chosen


def check(g, s, special, audit=True):
    expected = dijkstra(g, s)
    d, q, stats = clocks(g, s, cap=1000000, special=special, audit=audit)
    assert d == expected
    assert len(q) == len(set(q)) == sum(x is not None for x in d)
    assert stats.relaxations == sum(len(g[v]) for v in q)
    assert stats.pops <= len(special)
    assert stats.inserted <= stats.drops + stats.rises + stats.starts
    return d, q, stats


def structures():
    """Exercise arbitrary finger updates, cascading cuts and equal keys."""
    from bisect import bisect_left
    from clock_queues import FibHeap, Levels
    rng = Random(774)
    n = 983
    tree, numbers = Levels(n), []

    def inorder(node, depth, heights):
        assert 1 <= len(node.keys) <= 3
        assert all(tree.where[x] is node for x in node.keys)
        if not node.children:
            heights.add(depth)
            return list(node.keys)
        assert len(node.children) == len(node.keys)+1
        data = []
        for j, child in enumerate(node.children):
            assert child.parent is node
            data += inorder(child, depth+1, heights)
            if j < len(node.keys):
                data.append(node.keys[j])
        return data

    def toggle(k):
        j = bisect_left(numbers, k)
        if j < len(numbers) and numbers[j] == k:
            numbers.pop(j)
            tree.remove(k, numbers[j] if j < len(numbers) else -1)
        else:
            p = numbers[j-1] if j else -1
            assert p == tree.predecessor(k)
            tree.add(k, p, numbers[j] if j < len(numbers) else -1)
            numbers.insert(j, k)

    for t in range(60000):
        toggle(t if t < n else rng.randrange(n))
        if t % 100 == 0:
            heights = set()
            assert tree.root.parent is None
            assert inorder(tree.root, 0, heights) == numbers and len(heights) == 1
    while numbers:
        toggle(numbers[-1])
    assert tree.root is None and not any(tree.where)
    assert tree.splits + tree.fusions < 2*(60000+n)
    heap, known = FibHeap(n), {}

    def delete_min():
        key, v = heap.pop()
        assert key == min(known.values()) and key == known.pop(v)

    for t in range(60000):
        if known and rng.random() < 0.32:
            delete_min()
        else:
            v = rng.randrange(n)
            value = known.get(v, 100000)-rng.randrange(1, 2000)
            heap.offer(v, value)
            known[v] = value
        assert len(known) == heap.size
        if known:
            assert heap.best.key == min(known.values())
    while known:
        delete_min()
    assert not heap and not any(heap.handle) and heap.cuts > 1000
    print(f"Clock queues: 120000 mixed operations plus drains, {tree.splits} splits, "
          f"{tree.fusions} fusions, {heap.cuts} cuts, {heap.links} links")


def main():
    structures()
    count = 0
    for vals in product([None, 0, 1, 7, 64], repeat=6):
        g = [[], [], []]
        for (u, v), w in zip(permutations(range(3), 2), vals):
            if w is not None:
                g[u].append((v, w))
        chosen = selection(g, True)
        for s in range(3):
            _, _, work = check(g, s, chosen)
            assert work.span <= 3*len(g)
            count += 1
    print(f"Clock solver: {count} exhaustive graph/source checks with optimal cover sizes")
    rng = Random(151201)
    for i in range(3000):
        n = rng.randrange(1, 10 if i < 500 else 55)
        g = [[] for _ in range(n)]
        s = rng.randrange(n)
        priority = [u for u in range(n) if rng.random() < 0.21]
        for _ in range(rng.randrange(1, 6*n+1)):
            u, v = rng.randrange(n), rng.randrange(n)
            w = rng.randrange(int(v not in priority), 10) << rng.randrange(35)
            if i % 23 == 0:
                w = Fraction(w, rng.randrange(1, 97))
            g[u].append((v, w))
        check(g, s, priority)
        selected = selection(g, i < 500)
        _, _, work = check(g, s, selected)
        assert work.span <= 3*n
    print("Clock solver: 6000 seeded multigraph checks, including rational lengths and zeros")
    # Two opposed slopes and a cross edge at every layer. Exponential global
    # spread, but the ratio of incident lengths never exceeds two.
    for h in [8, 64, 256, 1024]:
        g = [[] for _ in range(2*h+2)]
        for j in range(h+1):
            a, b = 2*j, 2*j+1
            g[a].append((b, 1 << j))
            g[b].append((a, 1 << j))
            if j < h:
                g[a].append((a+2, 1 << j))
                g[b+2].append((b, 1 << j))
        assert not selection(g, False)
        _, _, info = check(g, 0, [], audit=h < 100)
        sym = [row.copy() for row in g]
        for u, edges in enumerate(g):
            for v, w in edges:
                sym[v].append((u, w))
        check(sym, 0, [], audit=h < 100)
        print(f"Clock ladder: h={h}, n={len(g)}, spans={info.span}, "
              f"visits={info.alarm_scans}, ticks={info.ticks}, heap pops={info.pops}")
    # Disconnected regular components overlap in scale or skip enormous
    # gaps. Zero-cost arcs into the heap heads make the full graph cyclic.
    g = [[] for _ in range(180)]
    for i in range(60):
        a = i*3
        w = (1 << (10000*(i % 7)+i % 5))*(1+i % 3)
        g[a].append((a+1, 2*w))
        g[a+1].extend([(a+2,w), ((a+3) % 180,0)])
        g[a+2].extend([(a,w),((a+6) % 180, 0)])
    _, _, info = check(g, 0, selection(g, False))
    assert info.roots == 60 and info.span <= 180
    # A giant star shows that computing every requested common dyadic
    # class can cost extra work when a high-degree center spans many bands.
    star = [[(i, 1 << (i % 63)) for i in range(1, 2049)]] + [[] for _ in range(2048)]
    _, _, info = check(star, 0, [])
    assert info.locate > 4*len(star)
    # Force a wide first record, repeatedly decrease and move it down.
    g = [[(1, 1 << 700), (2,1)], [(2,1)], [(1,1)]]
    try:
        clocks(g, cap=20)
        raise AssertionError("range cap was ignored")
    except RangeExceeded:
        pass
    _, _, info = check(g, 0, [])
    assert info.drops >= 690
    assert hybrid(g)[0] == [0,2,1]
    # The clocks can settle expensive vertices before many cheaper ones.
    g = [[(i, 8 if i == 1 else 9 if i <= 91 else 10) for i in range(1, 181)]]+[[] for _ in range(180)]
    _, q, _ = check(g, 0, [])
    assert q[1] == 1 and q[2] > 91
    # Disjoint conflicting pairs force many exceptional heads even in a DAG.
    g = [[] for _ in range(301)]
    for i in range(100):
        g[i].extend([(100+2*i,1), (101+2*i,9)])
    assert len(selection(g, False)) == 200
    print("Clock solver: extreme gaps, high degree, early settlement, migration and cover stress passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    main()
