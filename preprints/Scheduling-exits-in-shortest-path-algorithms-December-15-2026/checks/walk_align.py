"""Exact seeded distances on [a,2a] by a maximal Eulerian subgraph.

Every cost is opaque. One binary search per active closed walk suffices.
A stopped pass may alternatively keep the small tours for a local solve.
"""
from bisect import bisect_right
from dataclasses import dataclass
from graph_tools import record
from window_reduction import by_components, two_via_one


@dataclass
class Work:
    tours: int = 0
    active: int = 0
    walked: int = 0
    moves: int = 0
    budget: int = 0
    components: int = 0
    local: int = 0


def circuits(n, edges):
    """Delete cycles on the active path. Join overlapping cycles by Hierholzer."""
    todo = [[] for _ in range(n)]
    chosen = [[] for _ in range(n)]
    for x, y, _ in edges:
        if x != y:
            todo[x].append(y)
    pos = [-1]*n
    stack = []
    order = []
    for r in range(n):
        if pos[r] == -2:
            continue
        assert pos[r] == -1
        stack.append(r)
        pos[r] = 0
        while stack:
            x = stack[-1]
            if not todo[x]:
                pos[x] = -2
                order.append(stack.pop())
                continue
            y = todo[x].pop()
            if pos[y] == -1:
                pos[y] = len(stack)
                stack.append(y)
            elif pos[y] >= 0:
                chosen[x].append(y)
                while stack[-1] != y:
                    v = stack.pop()
                    pos[v] = -1
                    chosen[stack[-1]].append(v)
    walks = []
    for r in range(n):
        if chosen[r]:
            stack.append(r)
            tail = []
            while stack:
                x = stack[-1]
                if chosen[x]:
                    stack.append(chosen[x].pop())
                else:
                    tail.append(stack.pop())
            assert tail[0] == tail[-1] == r
            walks.append(tail[:0:-1])
    return walks, order[::-1]


def place(tours, raw, a, steps, work):
    marks = [None]*len(raw)
    for tour in tours:
        work.tours += 1
        work.walked += len(tour)
        start = min((i for i, x in enumerate(tour) if raw[x] is not None
                     and raw[x] < steps[-1]), key=lambda i: raw[tour[i]], default=None)
        if start is None:
            continue
        work.active += 1
        work.budget += len(steps).bit_length()
        t = raw[tour[start]]
        base = j = bisect_right(steps, t)-1
        shifts = 0
        for off in range(len(tour)):
            x = tour[(start+off) % len(tour)]
            if raw[x] is not None:
                t = min(t, raw[x])
            old = j
            while t < steps[j]:
                j -= 1
            while j+1 < len(steps) and steps[j+1] <= t:
                j += 1
            assert base <= j <= old+2
            shifts += abs(old-j)
            if j < len(steps)-1 and (marks[x] is None or t < marks[x][0]):
                marks[x] = (t, j)
            t += a+a
        assert shifts+j-base <= 4*(len(tour)-1)
        work.moves += shifts
    return marks


def component(n, edges, seeds, work, small=0):
    """Strongly connected with a finite start. small=0 uses a DAG first pass."""
    work.components += 1
    a = min(w for _, _, w in edges)
    steps = [min(z for z in seeds if z is not None)]
    for _ in range(2*n):
        steps.append(steps[-1]+a)
    g = [[] for _ in range(n)]
    for x, y, w in edges:
        g[x].append((y, w))
    tours, order = circuits(n, edges)
    long = [t for t in tours if len(t) > small]
    mark = [False]*n
    for t in long:
        for x in t:
            mark[x] = True
    if len(long) == len(tours):
        raw = list(seeds)
        for x in order:
            if mark[x] or raw[x] is None:
                continue
            for y, w in g[x]:
                z = raw[x]+w
                if raw[y] is None or raw[y] > z:
                    raw[y] = z
    else:
        def local(s, arcs, c):
            work.local += s+len(arcs)
            return component(s, arcs, c, work)
        raw = by_components(n, [(x,y,w) for x,y,w in edges if not mark[x]], seeds, local)
    if not long:
        return raw
    ready = place(long, raw, a, steps, work)
    second = record(g, list(range(n)), ready, steps, steps[-1])
    for x, (c, _) in second.items():
        if raw[x] is None or c < raw[x]:
            raw[x] = c
    assert all(c is not None and c < steps[-1] for c in raw)
    return raw


def solve(n, edges, seeds, *, work=None, small=0):
    a = min((w for _, _, w in edges), default=1)
    if a <= 0 or any(w > a+a for _, _, w in edges):
        raise ValueError("one positive range required")
    if work is None:
        work = Work()
    def one(s, e, c):
        return component(s, e, c, work, small)
    return by_components(n, edges, seeds, one)


def two(n, edges, *, work=None, small=0):
    if work is None:
        work = Work()
    return two_via_one(n, edges, lambda s,e,c: component(s,e,c,work,small))[0]
