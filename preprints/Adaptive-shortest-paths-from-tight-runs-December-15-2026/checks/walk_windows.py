"""Source distances with a hierarchy of length intervals and local walks.

Input edge records are (tail, head, length). For an undirected input give
one record per edge. A seed is an optional cost of starting at a vertex.
Undirected zero-length components are contracted. Seeds may be zero.
Clocks use four times real time. No floors or weight-bit inspections.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from clock_queues import FibHeap


@dataclass
class Work:
    bands: int = 0
    walks: int = 0
    blocks: int = 0
    visits: int = 0
    shifts: int = 0
    windows: int = 0
    entrants: int = 0
    returns: int = 0
    arcs: int = 0
    found: int = 0
    examined: int = 0
    heap: bool = False


def four(x):
    y = x+x
    return y+y


def split(n, edges):
    """Cover by [a/2,2a] using pairwise more-than-doubled anchors."""
    if edges:
        lo = min(w for _, _, w in edges)
        if lo <= 0:
            raise ValueError("Positive lengths required")
        p = min((w for _, _, w in edges if lo+lo < w), default=None)
        if p is None:
            return [lo], [edges]
        if all(w <= p+p for _, _, w in edges):
            return [lo, p], [[e for e in edges if e[2] <= lo+lo],
                             [e for e in edges if lo+lo < e[2]]]
    anchors = []
    for _, _, w in edges:
        if w <= 0:
            raise ValueError("Positive lengths required")
        p = bisect_left(anchors, w)
        if p > 0 and w <= anchors[p-1]+anchors[p-1]:
            continue
        if p < len(anchors) and anchors[p] <= w+w:
            continue
        anchors.insert(p, w)
        if len(anchors) > n:
            return None, None
    groups = [[] for _ in anchors]
    for u, v, w in edges:
        j = bisect_right(anchors, w+w)-1
        assert anchors[j] <= w+w and w <= anchors[j]+anchors[j]
        groups[j].append((u, v, w))
    return anchors, groups


def heap_finish(n, edges, seeds, undirected, work):
    """Fallback if more than n anchors, or if a directed tour is missing."""
    g = [[] for _ in range(n)]
    for x, y, w in edges:
        if w < 0:
            raise ValueError("Nonnegative lengths required")
        g[x].append((y, w))
        if undirected:
            g[y].append((x, w))
    work.heap = True
    q = FibHeap(n)
    d = list(seeds)
    for v, c in enumerate(d):
        if c is not None:
            q.offer(v, c)
    while q:
        c, v = q.pop()
        for u, w in g[v]:
            work.arcs += 1
            if d[u] is None or c+w < d[u]:
                d[u] = c+w
                q.offer(u, d[u])
    return d, work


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


def near_order(lev, outside, pending, out, p, work):
    """Order only the light SCCs touched by a bounded forward search."""
    depth = {x: 0 for x in pending}
    queue = list(pending)
    for x in queue:
        if depth[x] >= p:
            continue
        for adj in (lev.edges[x], outside[x]):
            work.examined += len(adj)
            for y, _ in adj:
                if out[y] is None and y not in depth:
                    queue.append(y)
                    depth[y] = depth[x]+lev.a
    work.found += len(queue)
    comp = lev.comp
    dag = {comp[x]: [] for x in queue}
    deg = dict.fromkeys(dag, 0)
    for x in queue:
        work.examined += len(outside[x])
        for y, _ in outside[x]:
            if y in depth:
                dag[comp[x]].append(comp[y])
                deg[comp[y]] += 1
    order = [c for c in dag if deg[c] == 0]
    for c in order:
        for h in dag[c]:
            deg[h] -= 1
            if deg[h] == 0:
                order.append(h)
    assert len(order) == len(dag)
    return order


def forest(n, previous, added):
    """A spanning forest of the previous forest plus this band."""
    g = [[] for _ in range(n)]
    for u, v, _ in previous+added:
        g[u].append(v)
        g[v].append(u)
    tree = []
    seen = [False]*n
    for v in range(n):
        if seen[v]:
            continue
        seen[v] = True
        todo = [v]
        for x in todo:
            for y in g[x]:
                if not seen[y]:
                    seen[y] = True
                    tree.append((x, y, None))
                    todo.append(y)
    return tree


def tours(n, arcs, undirected):
    """Euler tours of a doubled forest or a balanced directed prefix."""
    g = [[] for _ in range(n)]
    balance = [0]*n
    for x, y, _ in arcs:
        g[x].append(y)
        if undirected:
            g[y].append(x)
        else:
            balance[x] -= 1
            balance[y] += 1
    if any(balance):
        return None
    found = [False]*n
    result = []
    for v in range(n):
        if found[v]:
            continue
        if not g[v]:
            result.append([v])
            continue
        stack, rev = [v], []
        while stack:
            x = stack[-1]
            found[x] = True
            if g[x]:
                stack.append(g[x].pop())
            else:
                rev.append(stack.pop())
        assert rev[-1] == rev[0]
        result.append(rev[:0:-1])
    return result


def make_blocks(tour, a, up):
    # Merge a short tail into the block immediately before it.
    # A full tour may cost less than the width ratio, which can be enormous.
    L = len(tour)
    k, x = 1, a
    while k < L and (up is None or x < up):
        x += a
        k += 1
    out = [tour[j:j+k] for j in range(0, L, k)]
    if len(out) > 1 and len(out[-1]) < k:
        tail = out.pop()
        out[-1].extend(tail)
    return out


class Layer:
    def __init__(self, n, a, up, walks, added, undirected):
        self.a = a
        self.walks = walks
        self.blocks = []
        self.edges = [[] for _ in range(n)]
        self.comp, self.block = [-1]*n, [-1]*n
        self.chosen = [None]*n
        for c, tour in enumerate(walks):
            for b in make_blocks(tour, a, up):
                i = len(self.blocks)
                self.blocks.append(b)
                for v in b:
                    if self.comp[v] < 0:
                        self.comp[v], self.block[v] = c, i
        for u, v, w in added:
            self.edges[u].append((v, w))
            if undirected:
                self.edges[v].append((u, w))


def endpoints(minimum, limit, a, length):
    """Generate right endpoints only. The first interval can start at limit-a."""
    x = four(minimum)
    ends = []
    # In a closed walk all vertices have offers at most 8a*length later.
    for _ in range(4*length+2):
        if limit is None or x+a+a+a <= limit:
            x = x+a+a
            ends.append(x)
        else:
            if x+a+a < limit:
                ends.append(x+a)
            ends.append(limit)
            break
    return ends


def put_min(table, v, cost):
    if v not in table or cost < table[v]:
        table[v] = cost


def solve(n, edges, seeds=None, *, undirected=True, strict=False, audit=False):
    """Return all distances and work counters. Default source is vertex zero.

    Set strict=True to reject any fallback. Directed prefixes use
    a sufficient balance condition, waived at the top for one start.
    At a proper bottom level only arcs internal to each SCC need balance.
    """
    if n < 1:
        raise ValueError("Graph must be nonempty")
    if seeds is None:
        seeds = [0]+[None]*(n-1)
    if len(seeds) != n or any(x is not None and x < 0 for x in seeds):
        raise ValueError("Need one nonnegative cost or None per vertex")
    work = Work()
    edges = list(edges)
    if any(w < 0 for _, _, w in edges):
        raise ValueError("Nonnegative lengths required")
    if any(w == 0 for _, _, w in edges):
        if not undirected:
            if strict:
                raise ValueError("Need positive directed lengths")
            return heap_finish(n, edges, seeds, undirected, work)
        adj = [[] for _ in range(n)]
        for u, v, w in edges:
            if w == 0:
                adj[u].append(v)
                adj[v].append(u)
        ids, costs = [-1]*n, []
        for v in range(n):
            if ids[v] >= 0:
                continue
            ids[v] = len(costs)
            todo, best = [v], seeds[v]
            for u in todo:
                if seeds[u] is not None and (best is None or seeds[u] < best):
                    best = seeds[u]
                for x in adj[u]:
                    if ids[x] < 0:
                        ids[x] = ids[v]
                        todo.append(x)
            costs.append(best)
        smaller = [(ids[x], ids[y], w) for x, y, w in edges if ids[x] != ids[y]]
        d, work = solve(len(costs), smaller, costs, strict=strict, audit=audit)
        return [d[x] for x in ids], work
    anchors, groups = split(n, edges)
    if anchors is None:
        if strict:
            raise ValueError("Too many bands")
        return heap_finish(n, edges, seeds, undirected, work)
    work.bands = len(anchors)
    layers, old, outside = [], [], None
    for i, a in enumerate(anchors):
        added = groups[i]
        if i+1 == len(anchors) and sum(c is not None for c in seeds) <= 1:
            # One start needs no tour. All reachable shortest paths are simple
            # after deleting cycles. This is just an array for the root scan.
            circles = [list(range(n))]
        else:
            if undirected:
                old = forest(n, old, added)
            else:
                old.extend(added)
            if not undirected and i == 0 and len(anchors) > 1:
                scc = components(n, added)
                internal = []
                outside = [[] for _ in range(n)]
                for u, v, w in added:
                    if scc[u] == scc[v]:
                        internal.append((u, v, w))
                    else:
                        outside[u].append((v, w))
                added = internal
                circles = tours(n, internal, False)
            else:
                circles = tours(n, old, undirected)
        if circles is None:
            if strict:
                raise ValueError("Unbalanced directed band")
            return heap_finish(n, edges, seeds, undirected, work)
        up = anchors[i+1] if i+1 < len(anchors) else None
        layers.append(Layer(n, a, up, circles, added, undirected))
        work.walks += sum(map(len, circles))

    # An explicit stack of generators runs the recursive calls. One frame
    # spans one component in a single parent interval.
    out = [None]*n

    def frame(i, cid, limit, active):
        lev = layers[i]
        a = lev.a
        ends = endpoints(min(active.values()), limit, a, len(lev.walks[cid]))
        slots = [[] for _ in ends]
        work.windows += len(ends)
        work.entrants += len(active)
        blocks = {}
        for v, c in active.items():
            assert lev.comp[v] == cid and out[v] is None
            blocks[lev.block[v]] = True
        for bid in blocks:
            word = lev.blocks[bid]
            work.blocks += 1
            work.visits += len(word)
            j, bound = 0, None
            for v in word:
                if bound is not None:
                    bound += a+a
                if v not in active or lev.block[v] != bid:
                    continue
                # A repeated vertex in the tour needs just one occurrence.
                if lev.chosen[v] is active:
                    continue
                lev.chosen[v] = active
                c = active[v]
                bound = c if bound is None else min(bound, c)
                t = four(bound)
                while j and t < ends[j-1]:
                    j -= 1
                    work.shifts += 1
                while j < len(ends) and ends[j] <= t:
                    j += 1
                    work.shifts += 1
                # Offers past a truncated horizon cannot be tight.
                if j < len(ends):
                    slots[j].append((v, bound))
        for v in active:
            lev.chosen[v] = None

        settled, escape = [], {}
        for j, slot in enumerate(slots):
            if not slot:
                continue
            cut = ends[j]
            pending = {}
            for v, c in slot:
                if out[v] is None:
                    put_min(pending, v, c)
            if not pending:
                continue
            fresh, exits = [], []
            if i == 0:
                for v, c in pending.items():
                    out[v] = c
                    fresh.append(v)
            else:
                children = {}
                for v, c in pending.items():
                    h = layers[i-1].comp[v]
                    children.setdefault(h, {})[v] = c
                cross = i == 1 and outside is not None
                order = (near_order(layers[0], outside, pending, out, a, work)
                         if cross else children)
                for h in order:
                    if h not in children:
                        continue
                    sub = children.pop(h) if cross else children[h]
                    batch, extras = yield (i-1, h, cut, sub)
                    fresh.extend(batch)
                    exits.extend(extras.items())
                    if cross:
                        for x in batch:
                            for y, w in outside[x]:
                                work.arcs += 1
                                if out[y] is not None:
                                    continue
                                c = out[x]+w
                                if four(c) < cut:
                                    k = layers[0].comp[y]
                                    put_min(children.setdefault(k, {}), y, c)
                                else:
                                    exits.append((y, c))
                assert not cross or not children
            for u in fresh:
                for v, w in lev.edges[u]:
                    work.arcs += 1
                    if out[v] is None:
                        exits.append((v, out[u]+w))
            for v, c in exits:
                if out[v] is not None:
                    continue
                t = four(c)
                assert cut <= t < cut+four(a+a)
                dest = j+1
                while dest < len(ends) and ends[dest] <= t:
                    dest += 1
                assert dest <= j+9
                if dest < len(ends):
                    slots[dest].append((v, c))
                else:
                    put_min(escape, v, c)
            settled.extend(fresh)
        if audit:
            assert all(out[v] is not None for v in active)
        unused = {v:c for v,c in escape.items() if out[v] is None}
        assert not unused or (limit is not None and ends[-1] == limit)
        work.returns += len(unused)
        return settled, unused

    if not layers:
        return list(seeds), work
    roots = {}
    for v, c in enumerate(seeds):
        if c is not None:
            roots.setdefault(layers[-1].comp[v], {})[v] = c
    for top, initial in roots.items():
        stack = [frame(len(layers)-1, top, None, initial)]
        answer = None
        while stack:
            try:
                request = stack[-1].send(answer)
                stack.append(frame(*request))
                answer = None
            except StopIteration as end:
                stack.pop()
                answer = end.value
        assert not answer[1]
    if audit:
        assert work.found <= 14*n
        assert work.examined <= 28*len(edges)
        assert work.entrants <= n*work.bands
        assert work.returns <= 5*n*work.bands
        assert work.shifts <= 40*work.visits
        assert work.windows <= 10*work.visits
        assert work.visits <= 50*work.walks
    return out, work
