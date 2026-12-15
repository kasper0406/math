"""Seeded directed shortest paths by additive estimates and overlapping intervals.

Cost operations use only comparisons and addition. Each recursion node works
on an SCC with a strict cutoff. Absolute cell indices never use bits of costs.
"""
from bisect import bisect_right
from dataclasses import dataclass, field

from window_reduction import by_components
from cycle_seeds import partition, schedule, Work as RingWork, bounded_components
from window_reduction import two_via_one


@dataclass
class Work:
    mass: list = field(default_factory=list)
    payments: int = 0
    repeats: int = 0
    coarse: int = 0
    precise: int = 0
    dropped: int = 0
    duplicated: int = 0
    nodes: int = 0
    placement: RingWork = field(default_factory=RingWork)


def record(g, active, values, steps, limit):
    """Exact capped distances on a strongly connected block.

    values[x] is None or (cost, index of its unit cell). Cell boundaries
    are steps. A shortest path from the minimum costs at most 2(s-1)
    units inside an s-vertex block. No unaligned costs enter this routine.
    """
    inside = set(active)
    first = min((values[x][1] for x in active if values[x] is not None), default=None)
    if first is None:
        return {}
    slots = [[] for _ in range(min(len(steps)-1-first, 2*len(active)))]
    for x in active:
        t = values[x]
        if t is not None and t[1]-first < len(slots):
            slots[t[1]-first].append((x, t[0]))
    out = {}
    for h, items in enumerate(slots):
        j = h+first
        batch = {}
        for x, z in items:
            if x not in out and (x not in batch or z < batch[x]):
                batch[x] = z
        for x, z in batch.items():
            out[x] = (z, j)
        for x, z in batch.items():
            for y, w in g[x]:
                if y in inside and y not in out:
                    c = z+w
                    if c < limit:
                        p = advance(steps, j, c)
                        if p-first < len(slots):
                            slots[p-first].append((y, c))
    return out


def advance(steps, j, c):
    p = j+1
    if steps[p+1] <= c:
        p += 1
    assert steps[p] <= c < steps[p+1]
    return p


def lower_labels(g, seeds, steps, cap, a, k, work):
    """Return l with l <= min(d,cap) <= l + 5*k*a, in linear time."""
    n = len(g)
    rings, blocks = partition(g, k)
    # A token names its initial seed, including across zero-cost transfers.
    # After k winning vertices that origin pays for one binary search.
    hits = [0]*n
    paid = [None]*n
    token = [x if seeds[x] is not None else None for x in range(n)]
    fixed = [None]*n
    low = [cap]*n
    marked = [True]*n
    purchases = 0
    for block in blocks:
        group = set(block)
        origin = min((token[x] for x in block if token[x] is not None),
                     key=seeds.__getitem__, default=None)
        if origin is not None:
            if paid[origin] is None:
                hits[origin] += len(block)
                if hits[origin] >= k:
                    paid[origin] = bisect_right(steps, seeds[origin])-1
                    work.payments += 1
                    purchases += 1
            else:
                work.repeats += 1
            if paid[origin] is not None:
                z = seeds[origin]
                for x in block:
                    if fixed[x] is None or z < fixed[x][0]:
                        fixed[x] = (z, paid[origin])
                origin = None
        ans = record(g, block, fixed, steps, cap)
        for x in block:
            marked[x] = False
            if origin is not None:
                low[x] = seeds[origin]
            if x in ans:
                low[x] = min(low[x], ans[x][0])
            for y, w in g[x]:
                if y in group:
                    continue
                if origin is not None:
                    if token[y] is None or seeds[origin] < seeds[token[y]]:
                        token[y] = origin
                if x in ans:
                    c = ans[x][0]+w
                    if c < cap and (fixed[y] is None or c < fixed[y][0]):
                        fixed[y] = (c, advance(steps, ans[x][1], c))
    assert purchases*k <= n
    raw = [None]*n
    for x in range(n):
        if marked[x]:
            if token[x] is not None:
                low[x] = seeds[token[x]]
            if fixed[x] is not None:
                low[x] = min(low[x], fixed[x][0])
            if low[x] < cap:
                raw[x] = low[x]
    # Carry within each ring. Round the resulting offers DOWN by at most
    # k units. This is the only downward rounding after the residual pass.
    ends = [steps[i] for i in range(k, len(steps), k) if steps[i] < cap]
    ends.append(cap)
    slots = schedule(rings, raw, a, ends, work.placement)
    ready = [None]*n
    for i, items in enumerate(slots):
        j = k*i
        for x, _ in items:
            ready[x] = (steps[j], j)
    # Here g is an SCC, as required by the short-array optimization.
    for x, (c, _) in record(g, list(range(n)), ready, steps, cap).items():
        low[x] = min(low[x], c)
    return low


def split_grid(g, low, cap, width, k, work, *, joint=False):
    """Build local cell numbers, then minimize the repeated incidence count."""
    n = len(g)
    link = [[] for _ in g]
    keep = [[] for _ in g]
    mass = n
    for x, row in enumerate(g):
        mass += len(row)
        for y, w in row:
            if (low[x] < cap and low[y] < cap and
                    low[y] <= low[x]+width and low[x] <= low[y]+width):
                keep[x].append((y, w))
                link[x].append(y)
                link[y].append(x)
            else:
                work.dropped += 1
    cell = [-1]*n
    toll = [0]*k
    counts = [0]*k
    grids = []
    for r in range(n):
        if low[r] >= cap or cell[r] != -1:
            continue
        part = [r]
        cell[r] = -2
        for x in part:
            for y in link[x]:
                if cell[y] == -1:
                    cell[y] = -2
                    part.append(y)
        root = min(part, key=low.__getitem__)
        starts = [low[root]]
        for _ in range(len(part)+1):
            starts.append(starts[-1]+width)
        cell[root] = 0
        q = [root]
        for x in q:
            j = cell[x]
            assert starts[j] <= low[x] < starts[j+1]
            toll[j % k] += 1+len(g[x])
            counts[j % k] += 1
            for y in link[x]:
                if cell[y] == -2:
                    cell[y] = j-1 if low[y] < starts[j] else j+int(low[y] >= starts[j+1])
                    q.append(y)
        assert len(q) == len(part)
        grids.append((starts, q))
    if joint:
        # At least half the residues meet the vertex budget. Take the
        # least incidence weight among them, without multiplying by m.
        eligible = (i for i in range(k) if k*counts[i] <= 2*n)
        shift = min(eligible, key=toll.__getitem__)
        assert k*counts[shift] <= 2*n and k*toll[shift] <= 2*mass
    else:
        shift = min(range(k), key=toll.__getitem__)
        assert k*toll[shift] <= mass
    work.duplicated += toll[shift]
    groups = []
    for starts, part in grids:
        hi = max(cell[x] for x in part)+1
        table = []
        last = []
        for j in range(hi+1):
            if j == 0 or (j-1) % k == shift:
                last.append([])
            table.append(last[-1])
        for x in part:
            j = cell[x]
            table[j].append(x)
            if table[j+1] is not table[j]:
                table[j+1].append(x)
        for j in range(hi+1):
            if j == hi or table[j+1] is not table[j]:
                if table[j]:
                    groups.append((min(cap, starts[j+1]), table[j]))
                if starts[j+1] >= cap:
                    break
    return keep, groups, toll[shift]


def one_range(n, edges, seeds, *, work=None, audit=False, fast=True, base=2048,
              batch_depth=None, report=None):
    """One range and arbitrary starts, returning distances (None for infinity).

    audit=True also checks every internal estimate with independent Dijkstra.
    fast=False disables the short-spread and sparse-start shortcuts.
    batch_depth=j switches to threshold batches after j refinements, using
    a boundary shift that also controls the duplication of vertices.
    """
    if n < 1 or len(seeds) != n or any(v is not None and v < 0 for v in seeds):
        raise ValueError("invalid graph or starts")
    if base < 1024:
        raise ValueError("use a fixed base of at least 1024")
    if batch_depth is not None and (not isinstance(batch_depth,int) or batch_depth < 0):
        raise ValueError("expected a nonnegative batch depth")
    a = min((w for _, _, w in edges), default=1)
    if a <= 0 or any(w > a+a for _, _, w in edges):
        raise ValueError("expected one positive factor-two interval")
    if work is None:
        work = Work()

    def node(s, arcs, costs, span, limit, depth):
        work.nodes += 1
        if depth == len(work.mass):
            work.mass.append(0)
        mass = s+len(arcs)
        work.mass[depth] += mass
        span = min(span, 2*s)
        start = min(z for z in costs if z is not None)
        steps = [start]
        for _ in range(span):
            steps.append(steps[-1]+a)
        cap = steps[-1] if limit is None else min(limit, steps[-1])
        c = [z if z is not None and z < cap else None for z in costs]
        assert start < cap
        k = (span-1).bit_length()
        g = [[] for _ in range(s)]
        for x, y, w in arcs:
            g[x].append((y, w))
        small = min(span, 8)
        outliers = sum(z is not None and z >= steps[small] for z in c)
        if span <= base or (fast and outliers*k <= mass):
            work.precise += 1
            keys = [None]*s
            for x, z in enumerate(c):
                if z is None:
                    continue
                j = (bisect_right(steps, z)-1 if z >= steps[small]
                     else bisect_right(steps, z, hi=small+1)-1)
                keys[x] = (z, j)
            d = [None]*s
            for x, (t, _) in record(g, list(range(s)), keys, steps, cap).items():
                d[x] = t
            return d
        work.coarse += 1
        low = lower_labels(g, c, steps, cap, a, k, work)
        unit = a
        for _ in range(k-1):
            unit += a
        error = unit+unit+unit+unit+unit
        width = error+unit
        if audit:
            from cycle_check import oracle
            ref = oracle(s, arcs, c)
            assert all(low[y] <= low[x]+w for x, y, w in arcs)
            assert all(z is None or low[x] <= z for x, z in enumerate(c))
            for x, l in enumerate(low):
                z = cap if ref[x] is None else min(cap, ref[x])
                assert start <= l <= z <= l+error, (l, z, error)
        if depth == batch_depth:
            from profile_batches import solve
            # The estimate is for min(d,cap). Add cap as an offer at
            # every vertex. Nonnegative arcs keep all smaller answers exact.
            clipped = [cap if z is None else z for z in c]
            labels,stats = solve(s,arcs,clipped,low,width=a,audit=audit)
            assert len(stats.groups) <= 5*k+1
            if report is not None:
                report.append((depth,s,len(arcs),k,sum(z == cap for z in labels),stats.groups))
            ans = [z if z < cap else None for z in labels]
            if audit:
                assert ans == [z if z is not None and z < cap else None for z in ref]
            return ans
        kept, batches, extra = split_grid(g, low, cap, width, k, work,
                                        joint=batch_depth is not None)
        if batch_depth is not None:
            assert k*sum(len(xs) for _,xs in batches) <= (k+2)*s
        done = [None]*s
        total = 0
        assert 6*k*k < span
        length = width_times(width, k)
        for bound, members in batches:
            vertices = [x for x in members if done[x] is None]
            idx = {x: j for j, x in enumerate(vertices)}
            entries = [c[x] if c[x] is not None and c[x] < bound else None for x in vertices]
            if not any(z is not None for z in entries):
                continue
            assert min(z for z in entries if z is not None)+length >= bound
            sub = [(idx[x], idx[y], w) for x in vertices for y, w in kept[x] if y in idx]
            total += len(sub)+len(vertices)
            def child(t, e, b):
                return node(t, e, b, 6*k*k, bound, depth+1)
            ans = bounded_components(len(vertices), sub, entries, child, bound)
            fresh = []
            for x, z in zip(vertices, ans):
                if z is not None:
                    done[x] = z
                    fresh.append(x)
            for x in fresh:
                for y, w in kept[x]:
                    if done[y] is None:
                        z = done[x]+w
                        if z < cap and (c[y] is None or z < c[y]):
                            c[y] = z
        assert total <= mass+extra
        if audit:
            assert done == [z if z is not None and z < cap else None for z in ref]
        return done

    def full(s, e, c):
        return node(s, e, c, 2*s, None, 0)
    return by_components(n, edges, seeds, full), work


def width_times(w, k):
    t = w
    for _ in range(k-1):
        t += w
    return t


def two_ranges(n, edges, *, work=None, audit=False, fast=True, base=2048,
               batch_depth=None, report=None):
    if work is None:
        work = Work()
    a = min((w for _, _, w in edges), default=1)
    b = min((w for _, _, w in edges if w > a+a), default=a)
    if a <= 0 or any(w > b+b for _, _, w in edges):
        raise ValueError("expected two positive ranges")
    def one(s, e, c):
        return one_range(s, e, c, work=work, audit=audit, fast=fast, base=base,
                         batch_depth=batch_depth,report=report)[0]
    return two_via_one(n, edges, one)[0], work
