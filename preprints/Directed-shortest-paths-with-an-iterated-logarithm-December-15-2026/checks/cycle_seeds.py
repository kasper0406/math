"""Exact multi-source distances on one positive factor-two range.

Lengths are read only by addition and comparison. Seed costs can be arbitrary
nonnegative values or None. Integer indices are separate. The second entry
point reduces directed SSSP on two positive ranges to the first one.
"""
from bisect import bisect_right
from dataclasses import dataclass, field

from window_reduction import by_components, two_via_one


@dataclass
class Work:
    size: list = field(default_factory=list)
    calls: int = 0
    cycles: int = 0
    marked: int = 0
    placed: int = 0
    shifts: int = 0
    slabs: int = 0
    residual: int = 0
    reached: int = 0

    def charge(self, depth, amount):
        while len(self.size) <= depth:
            self.size.append(0)
        self.size[depth] += amount
        if depth:
            assert self.size[depth] <= 4*self.size[depth-1]


def lower(x, y):
    return y if x is None or (y is not None and y < x) else x


def partition(g, k):
    """Stop a path-based SCC search whenever a merge reaches k.

    Each heavy output lists small SCCs arranged on a directed cycle.
    The rest are returned in topological order. Stack boundaries index
    the current vertex stack. Pending contains only unfinished scans.
    """
    assert k >= 2
    n = len(g)
    rank = [-1]*n
    active = [False]*n
    index = [0]*n
    path, start, pending = [], [], []
    rings, small = [], []

    def enter(x):
        start.append(len(path))
        rank[x] = len(path)
        active[x] = True
        path.append(x)
        pending.append(x)

    def cut(lo):
        for x in path[lo:]:
            active[x] = False
        del path[lo:]
        while pending and not active[pending[-1]]:
            pending.pop()

    for v in range(n):
        if rank[v] >= 0:
            continue
        enter(v)
        while path:
            if not pending or rank[pending[-1]] < start[-1]:
                lo = start.pop()
                small.append(path[lo:])
                cut(lo)
                continue
            u = pending[-1]
            if index[u] == len(g[u]):
                pending.pop()
                continue
            y, _ = g[u][index[u]]
            index[u] += 1
            if rank[y] < 0:
                enter(y)
            elif active[y] and rank[y] < start[-1]:
                cuts = [len(path)]
                while start[-1] > rank[y]:
                    cuts.append(start.pop())
                if len(path)-start[-1] >= k:
                    lo = start.pop()
                    cuts.append(lo)
                    rings.append([path[cuts[j]:cuts[j-1]]
                                  for j in range(len(cuts)-1, 0, -1)])
                    cut(lo)
    return rings, small[::-1]


def schedule(rings, first, a, ends, work):
    """Place only the large merges, in coarse windows of width k*a."""
    slots = [[] for _ in ends]
    for ring in rings:
        work.cycles += 1
        work.marked += sum(map(len, ring))
        mins = [min((first[x] for x in block if first[x] is not None), default=None)
                for block in ring]
        at = min((i for i, t in enumerate(mins) if t is not None),
                 key=mins.__getitem__, default=None)
        if at is None:
            continue
        t = mins[at]
        base = j = bisect_right(ends, t)
        assert j < len(ends)
        moves = 0
        for offset in range(len(ring)):
            i = (at+offset) % len(ring)
            block = ring[i]
            t = lower(t, mins[i])
            while j and t < ends[j-1]:
                j -= 1
                moves += 1
            while j+1 < len(ends) and ends[j] <= t:
                j += 1
                moves += 1
            # The next block is reachable in at most len(block) steps.
            for _ in block:
                t += a+a
            for x in block:
                if first[x] is None:
                    continue
                z = min(first[x], t)
                b = j
                while b < len(ends) and ends[b] <= z:
                    b += 1
                assert base <= j <= b < len(ends) and b <= j+2
                slots[b].append((x, z))
                work.placed += 1
        assert moves <= 4*len(ring)
        work.shifts += moves
    return slots


def put(table, x, z):
    if x not in table or z < table[x]:
        table[x] = z


def region(g, pending, done, k):
    """Vertices within k-1 unsettled hops and their induced graph."""
    q = list(pending)
    dist = dict.fromkeys(q, 0)
    for x in q:
        if dist[x]+1 >= k:
            continue
        for y, _ in g[x]:
            if done[y] is None and y not in dist:
                dist[y] = dist[x]+1
                q.append(y)
    idx = {x: j for j, x in enumerate(q)}
    sub = [(idx[x], idx[y], w) for x in q for y, w in g[x] if y in idx]
    return q, sub


def one_range(n, edges, seeds, *, base=16, work=None):
    """Solve any digraph via SCCs. base is a fixed small horizon cutoff."""
    if base < 8:
        raise ValueError("base must be at least eight")
    if len(seeds) != n or any(z is not None and z < 0 for z in seeds):
        raise ValueError("invalid seeds")
    if work is None:
        work = Work()
    a = min((w for _, _, w in edges), default=1)
    if a <= 0 or any(w > a+a for _, _, w in edges):
        raise ValueError("need a positive factor-two interval")

    def component(size, arcs, costs, span, limit, depth):
        # This graph is strongly connected with at least one finite seed.
        work.calls += 1
        work.charge(depth, size+len(arcs))
        start = min(z for z in costs if z is not None)
        span = min(span, 2*size)
        cap = start
        for _ in range(span):
            cap += a
        if limit is not None:
            cap = min(cap, limit)
        d = [z if z is not None and z < cap else None for z in costs]
        assert start < cap
        if span <= base:
            for _ in range(span-1):
                change = False
                for x, y, w in arcs:
                    if d[x] is None:
                        continue
                    z = d[x]+w
                    if z < cap and (d[y] is None or z < d[y]):
                        d[y] = z
                        change = True
                if not change:
                    break
            return d

        k = (span-1).bit_length()
        assert 2*k < span
        g = [[] for _ in range(size)]
        for x, y, w in arcs:
            g[x].append((y, w))
        rings, order = partition(g, k)
        work.residual += sum(map(len, order))
        for block in order:
            subcost = [d[x] for x in block]
            if all(z is None for z in subcost):
                continue
            idx = {x: j for j, x in enumerate(block)}
            if len(block) > 1:
                sub = [(idx[x], idx[y], w) for x in block for y, w in g[x] if y in idx]
                ans = component(len(block), sub, subcost, 2*len(block), cap, depth+1)
                for x, z in zip(block, ans):
                    d[x] = z
            for x in block:
                if d[x] is None:
                    continue
                for y, w in g[x]:
                    if y not in idx:
                        z = d[x]+w
                        if z < cap:
                            d[y] = lower(d[y], z)
        if not rings:
            return d
        width = a
        for _ in range(k-1):
            width += a
        ends, cursor = [], start
        while cursor < cap:
            cursor = min(cursor+width, cap)
            ends.append(cursor)
        assert len(ends) <= span
        work.slabs += len(ends)
        slots = schedule(rings, d, a, ends, work)
        done = [None]*size
        touched = [0]*size
        for i, offers in enumerate(slots):
            pending = {}
            for v, z in offers:
                if done[v] is None:
                    put(pending, v, z)
            if not pending:
                continue
            q, sub = region(g, pending, done, k)
            work.reached += len(q)
            for x in q:
                touched[x] += 1
                assert touched[x] <= 3
            subcost = [pending.get(x) for x in q]
            def child(s, e, c):
                return component(s, e, c, k, ends[i], depth+1)
            # Ignore outgoing offers at/above the slab end during the SCC pass.
            ans = bounded_components(len(q), sub, subcost, child, ends[i])
            fresh = []
            for x, z in zip(q, ans):
                if z is not None:
                    done[x] = z
                    fresh.append(x)
            for x in fresh:
                for y, w in g[x]:
                    if done[y] is not None:
                        continue
                    z = done[x]+w
                    assert z >= ends[i]
                    if z < cap:
                        assert i+1 < len(ends) and z < ends[i+1]
                        slots[i+1].append((y, z))
        return [lower(x, y) for x, y in zip(d, done)]

    def root(s, e, c):
        return component(s, e, c, 2*s, None, 0)
    return by_components(n, edges, seeds, root), work


def bounded_components(n, edges, seeds, child, limit):
    def filtered(s, e, c):
        valid = [z if z is not None and z < limit else None for z in c]
        if all(z is None for z in valid):
            return [None]*s
        return child(s, e, valid)
    labels = by_components(n, edges, seeds, filtered)
    return [z if z is not None and z < limit else None for z in labels]


def two_ranges(n, edges, *, base=16):
    """Single source at zero, no restrictions on orientations or balance."""
    work = Work()
    a = min((w for _, _, w in edges), default=1)
    b = min((w for _, _, w in edges if w > a+a), default=a)
    if a <= 0 or any(w > b+b for _, _, w in edges):
        raise ValueError("need at most two positive ranges")
    def one(s, e, c):
        return one_range(s, e, c, base=base, work=work)[0]
    return two_via_one(n, edges, one)[0], work
