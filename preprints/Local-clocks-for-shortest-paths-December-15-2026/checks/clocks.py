"""Exact nonnegative-weight SSSP by locally spaced alarms.

Only comparisons, copies and additions on weights. Output uses None for
unreachable vertices. The optional range cap bounds work before fallback.
See the accompanying proof for the RAM implementation and work proof.
"""
from dataclasses import dataclass
from clock_queues import FibHeap, Levels


class RangeExceeded(Exception):
    """Retry with a general solver if the dyadic range budget is too small."""


@dataclass
class Work:
    span: int = 0
    locate: int = 0
    ticks: int = 0
    checks: int = 0
    alarm_scans: int = 0
    rises: int = 0
    drops: int = 0
    relaxations: int = 0
    settled: int = 0
    inserted: int = 0
    roots: int = 0
    starts: int = 0
    pops: int = 0


def median(xs):
    """Deterministic linear selection by groups of five."""
    def select(a, k):
        if len(a) < 16:
            return sorted(a)[k]
        med = []
        for j in range(0, len(a), 5):
            g = sorted(a[j:j+5])
            med.append(g[len(g)//2])
        pivot = select(med, len(med)//2)
        small = [x for x in a if x < pivot]
        if k < len(small):
            return select(small, k)
        large = [x for x in a if pivot < x]
        before = len(a)-len(large)
        if k >= before:
            return select(large, k-before)
        return pivot
    return select(xs, len(xs)//2)


def select_heads(adj):
    """Return heap vertices, forced singletons and disjoint conflicting pairs.

    Deleting arcs into the returned vertices leaves positive lengths with
    ratio at most eight at each vertex. Any deletion by heads attaining
    ratio two must include each singleton and hit every pair.
    """
    n = len(adj)
    incidence = [[] for _ in adj]
    for u, edges in enumerate(adj):
        for v, w in edges:
            if w < 0:
                raise ValueError("Negative weight")
            incidence[u].append((v, w))
            incidence[v].append((v, w))
    low, high, stamp = [None]*n, [None]*n, [-1]*n
    flagged = [False]*n
    forced, pairs = [], []
    for u, edges in enumerate(incidence):
        heads = []
        for v, w in edges:
            if flagged[v]:
                continue
            if stamp[v] != u:
                heads.append(v)
                low[v] = high[v] = w
                stamp[v] = u
            else:
                low[v] = min(w, low[v])
                high[v] = max(w, high[v])
        active = []
        for v in heads:
            if low[v] == 0 or low[v]+low[v] < high[v]:
                forced.append(v)
                flagged[v] = True
            else:
                active.append(v)
        if not active:
            continue
        mid = median([low[v] for v in active])
        below, above, lower, upper = [], [], [], []
        for v in active:
            a = low[v]
            if a+a < mid:
                below.append(v)
            elif mid+mid < a:
                above.append(v)
            else:
                if a <= mid:
                    lower.append(v)
                if mid <= a:
                    upper.append(v)

        def pair(x, y):
            assert not flagged[x] and not flagged[y] and low[x]+low[x] < low[y]
            flagged[x] = flagged[y] = True
            pairs.append((x, y))
        while below and above:
            pair(below.pop(), above.pop())
        while below:
            pair(below.pop(), upper.pop())
        while above:
            pair(lower.pop(), above.pop())
    return [v for v in range(n) if flagged[v]], forced, pairs


def hybrid(adj, source=0, audit=False):
    selected, _, _ = select_heads(adj)
    return clocks(adj, source, special=selected, audit=audit)


def clocks(adj, source=0, cap=None, audit=False, special=()):
    """Clock solver with optional heads scheduled by exact heap minima.

    See the accompanying proof for the data structures and the model of computation.
    """

    n = len(adj)
    if not 0 <= source < n:
        raise ValueError("Invalid source")
    info = Work()
    priority = [False]*n
    for v in special:
        priority[v] = True
    seen = [False]*n
    seen[source] = True
    visit = [source]
    low, high = [None]*n, [None]*n
    neighbors = [[] for _ in adj]
    for u in visit:
        for v, w in adj[u]:
            if w < 0:
                raise ValueError("Negative weight")
            if not seen[v]:
                seen[v] = True
                visit.append(v)
            if priority[v]:
                continue
            if w == 0:
                raise ValueError("Every zero edge must enter a priority vertex")
            neighbors[u].append(v)
            neighbors[v].append(u)
            for z in (u, v):
                if low[z] is None or w < low[z]:
                    low[z] = w
                if high[z] is None or high[z] < w:
                    high[z] = w
    dist = [None]*n
    dist[source] = 0
    order = [source]
    info.settled = 1
    if cap is None:
        cap = (n+sum(map(len, adj))) * max(3, n.bit_length())
    # Group regular edges in weak components. Each component contains
    # either the source or a priority vertex.
    marked = [False]*n
    roots = []
    for v in visit:
        if marked[v] or low[v] is None:
            continue
        path, root = [v], v
        marked[v] = True
        for u in path:
            if low[u] < low[root]:
                root = u
            for z in neighbors[u]:
                if not marked[z]:
                    path.append(z)
                    marked[z] = True
        roots.append(root)
    roots.sort(key=lambda v: low[v])
    info.roots = len(roots)
    assert len(roots) <= 1+sum(priority)
    unit = []
    lo, hi = [-1]*n, [-1]*n
    pointer = 0
    for root in roots:
        if not unit or unit[-1]+unit[-1] <= low[root]:
            unit.append(low[root])
        while pointer+1 < len(unit) and unit[pointer+1] <= low[root]:
            pointer += 1
        lo[root] = pointer
        walk = [(root, pointer, pointer)]
        for v, j, last in walk:
            if low[v] < unit[j]:
                while low[v] < unit[j]:
                    j -= 1
            elif last > j and unit[j+1] <= low[v]:
                j += 1
                while j < last:
                    info.locate += 1
                    mid = (j+last+1)//2
                    if unit[mid] <= low[v]:
                        j = mid
                    else:
                        last = mid-1
            lo[v] = j
            while unit[j]+unit[j] <= high[v]:
                if j+1 == len(unit):
                    unit.append(unit[j]+unit[j])
                assert unit[j+1] == unit[j]+unit[j]
                info.span += 1
                if info.span > cap:
                    raise RangeExceeded
                j += 1
            hi[v] = j
            for a in neighbors[v]:
                if lo[a] < 0:
                    lo[a] = 0
                    walk.append((a, lo[v], hi[v]))
    # Sorted linked list of occupied levels. Temporary empty levels serve
    # as fingers and are removed together before the next tick.
    size = len(unit)
    prev, nxt = [-1]*size, [-1]*size
    live = [False]*size
    tree = Levels(size)
    deadline = [None]*size
    first = -1
    head = [-1]*size
    left, right, level = [-1]*n, [-1]*n, [-1]*n
    done = [False]*n
    done[source] = True
    touched = []
    time = 0

    def ensure(i, p):
        nonlocal first
        if live[i]:
            return
        b = first if p < 0 else nxt[p]
        assert (p < 0 or p < i) and (b < 0 or i < b)
        tree.add(i, p, b)
        prev[i], nxt[i] = p, b
        if b >= 0:
            prev[b] = i
        if p < 0:
            first = i
            deadline[i] = time
        else:
            nxt[p] = i
            deadline[i] = deadline[p]
        live[i] = True
        info.inserted += 1
        touched.append(i)

    def cleanup():
        nonlocal first
        for i in touched:
            if live[i] and head[i] < 0:
                a, b = prev[i], nxt[i]
                tree.remove(i, b)
                if a < 0:
                    first = b
                else:
                    nxt[a] = b
                if b >= 0:
                    prev[b] = a
                live[i] = False
        touched.clear()

    def remove(v):
        i = level[v]
        a, b = left[v], right[v]
        if a < 0:
            head[i] = b
        else:
            right[a] = b
        if b >= 0:
            left[b] = a
        level[v] = -1
        touched.append(i)

    def place(v, i):
        # A first offer starts at the smaller endpoint maximum. An old
        # record only moves down, even if repeatedly improved.
        while i > lo[v] and dist[v] <= time+unit[i]+unit[i]+unit[i]:
            ensure(i-1, prev[i])
            i -= 1
            info.drops += 1
        if dist[v] <= time+unit[i]+unit[i]+unit[i]:
            assert i == lo[v]
            done[v] = True
            order.append(v)
            info.settled += 1
            return
        a = head[i]
        if a >= 0:
            left[a] = v
        left[v], right[v] = -1, a
        head[i] = v
        level[v] = i

    heap = FibHeap(n)

    def send(u):
        if lo[u] >= 0:
            if not live[lo[u]]:
                assert priority[u] or u == source
                # A known-neighbor update suffices in all other cases.
                ensure(lo[u], tree.predecessor(lo[u]))
                info.starts += 1
            for j in range(lo[u]+1, hi[u]+1):
                info.rises += 1
                ensure(j, j-1)
        for v, w in adj[u]:
            info.relaxations += 1
            if done[v]:
                continue
            c = dist[u]+w+w+w+w
            if dist[v] is not None and dist[v] <= c:
                continue
            dist[v] = c
            if priority[v]:
                heap.offer(v, c)
                continue
            i = level[v]
            if i < 0:
                i = min(hi[u], hi[v])
            else:
                remove(v)
            assert live[i]
            place(v, i)
            assert not done[v]

    send(source)
    cleanup()
    if audit:
        for v in visit:
            if low[v] is None:
                continue
            assert unit[lo[v]] <= low[v] < unit[lo[v]]+unit[lo[v]]
            assert unit[hi[v]] <= high[v] < unit[hi[v]]+unit[hi[v]]
    inspected = [0]*n if audit else None
    while True:
        if first < 0 and not heap:
            break
        if audit:
            # Debugging code only. Check the global postconditions between ticks.
            i, p = first, -1
            while i >= 0:
                assert live[i] and prev[i] == p and head[i] >= 0
                assert time <= deadline[i] <= time+unit[i]
                if p >= 0:
                    assert p < i and deadline[p] <= deadline[i]
                v = head[i]
                while v >= 0:
                    assert not done[v] and level[v] == i
                    assert lo[v] <= i <= hi[v]
                    assert deadline[i]+unit[i]+unit[i] < dist[v]
                    assert dist[v] <= deadline[i]+11*unit[i]
                    v = right[v]
                p, i = i, nxt[i]
        info.ticks += 1
        start = len(order)
        if heap and (first < 0 or heap.best.key <= deadline[first]):
            time, q = heap.pop()
            assert not done[q] and priority[q]
            done[q] = True
            order.append(q)
            info.settled += 1
            info.pops += 1
        else:
            time = deadline[first]
        # Refresh the smallest level and any successors whose deadline
        # would be passed by the last refreshed level. Freeze the prefix.
        prefix = []
        i = first
        while i >= 0:
            info.checks += 1
            if (time+unit[prefix[-1]] if prefix else time) < deadline[i]:
                break
            prefix.append(i)
            deadline[i] = time+unit[i]
            i = nxt[i]
        for i in prefix:
            v = head[i]
            while v >= 0:
                b = right[v]
                info.alarm_scans += 1
                if audit:
                    inspected[v] += 1
                if dist[v] <= time+unit[i]+unit[i]+unit[i]:
                    remove(v)
                    place(v, i)
                v = b
        for j in range(start, len(order)):
            send(order[j])
        cleanup()
    assert info.settled == len(visit)
    assert info.starts <= 1+sum(priority)
    assert info.drops <= info.span and info.rises == info.span
    assert info.ticks <= info.alarm_scans+info.pops
    assert info.alarm_scans <= 24*(info.span+len(visit))
    if audit:
        assert all(inspected[v] <= 24*(1+hi[v]-lo[v]) for v in visit)
    # Stored lengths are fourfold. Reconstruct the unscaled values with
    # additions along tight arcs in the finalization order.
    result = [None]*n
    result[source] = 0
    for u in order:
        assert result[u] is not None
        for v, w in adj[u]:
            if result[v] is None and dist[u]+w+w+w+w == dist[v]:
                result[v] = result[u]+w
    return result, order, info
