"""Prediction repair by small mergers, then a queue on heavy roots only.

Arc lengths are nonnegative. Starting costs may be signed. All numerical
operations on real input data use only addition and comparison.
"""
from dataclasses import dataclass, field

from clock_queues import FibHeap
from graph_tools import components


@dataclass
class Work:
    threshold: int
    extracted: int = 0
    links: int = 0
    heavy: list = field(default_factory=list)
    light: list = field(default_factory=list)
    order: list = field(default_factory=list)
    mass: int = 0
    joins: int = 0
    calls: int = 0
    committed: int = 0
    rolled: int = 0
    revised: int = 0


class Exceeded(Exception):
    pass


class Event:
    """Leftist heap of offset + arc weight - baseline at head."""
    __slots__ = ("dest", "tail", "val", "base", "weight", "lazy", "left", "right", "rank")

    def __init__(self, x, y, w, base):
        self.tail, self.dest, self.weight = x, y, w
        self.val, self.base, self.lazy = w, base, 0
        self.rank, self.left, self.right = 1, None, None


def shift(a, z):
    if a is not None:
        a.val = a.val+z
        a.lazy = a.lazy+z


def meld(a, b, stats):
    if a is None:
        return b
    if b is None:
        return a
    stats.joins += 1
    if b.val+a.base < a.val+b.base:
        a, b = b, a
    shift(a.left, a.lazy)
    shift(a.right, a.lazy)
    a.lazy = 0
    a.right = meld(a.right, b, stats)
    if a.left is None or a.left.rank < a.right.rank:
        a.left, a.right = a.right, a.left
    a.rank = 1 if a.right is None else 1+a.right.rank
    return a


def build(items, stats):
    while len(items) > 1:
        row = [meld(items[i-1], items[i], stats) for i in range(1, len(items), 2)]
        if len(items) % 2:
            row.append(items[-1])
        items = row
    return items[0] if items else None


def coarsen(g, d, stats, budget=None):
    n, b = len(g), stats.threshold
    mass = [1+len(row) for row in g]
    stats.mass = sum(mass)
    q = [build([Event(x, y, w, d[y]) for y, w in row], stats) if mass[x] < b
         else None for x, row in enumerate(g)]
    root = [True]*n
    children = [[] for _ in range(n)]
    for x in range(n):
        while root[x] and mass[x] < b:
            if budget is not None and stats.joins > budget:
                raise Exceeded
            e = q[x]
            if e is None or not d[x]+e.val < e.base:
                break
            shift(e.left, e.lazy)
            shift(e.right, e.lazy)
            q[x] = meld(e.left, e.right, stats)
            stats.extracted += 1
            y = e.dest
            assert y != x
            if not root[y] or mass[y] >= b:
                continue
            root[y] = False
            children[e.tail].append((y, e.weight))
            mass[x] += mass[y]
            stats.links += 1
            if mass[x] < b:
                shift(q[y], e.val)
                q[x] = meld(q[x], q[y], stats)
            q[y] = None
    roots = [x for x in range(n) if root[x]]
    big = [root[x] and mass[x] >= b for x in range(n)]
    owner, delta = [None]*n, [0]*n
    order = list(roots)
    for x in roots:
        owner[x] = x
    for x in order:
        for y, w in children[x]:
            order.append(y)
            owner[y], delta[y] = owner[x], delta[x]+w
            assert d[owner[y]]+delta[y] < d[y]
    assert len(order) == n
    arcs = [[] for _ in range(n)]
    for u, row in enumerate(g):
        x = owner[u]
        for y, w in row:
            if root[y] and x != y:
                c = delta[u]+w
                assert big[x] or big[y] or not d[x]+c < d[y]
                arcs[x].append((y, c))
    return roots, big, owner, delta, arcs


def propose(g, d, threshold=None, refine=True, budget=None):
    """One pass on a reachable graph with a finite upper bound at every vertex."""
    n = len(g)
    b = max(n.bit_length(), 1) if threshold is None else threshold
    assert b > 0
    stats = Work(b)
    roots, big, owner, delta, arcs = coarsen(g, d, stats, budget)
    label, done = list(d), [False]*n
    heap = FibHeap(n)
    for x in roots:
        if not big[x]:
            for y, w in arcs[x]:
                if big[y] and d[x]+w < label[y]:
                    label[y] = d[x]+w
    for x in roots:
        if big[x]:
            heap.offer(x, label[x])
    inside, trial = [False]*n, [None]*n
    seq = []
    while heap:
        value, x = heap.pop()
        assert label[x] == value and not done[x]
        done[x] = True
        stats.heavy.append(x)
        wave = [x]
        for a in wave:
            for y, w in arcs[a]:
                stats.calls += 1
                t = label[a]+w
                if not big[y] and not done[y] and t < label[y]:
                    label[y], done[y] = t, True
                    stats.light.append(y)
                    wave.append(y)
        seq.extend(wave)
        if refine and len(wave) > 1:
            # One simultaneous local correction, accepted only with closure
            # inside the wave and no changes needed at still-idle light roots.
            for a in wave:
                inside[a], trial[a] = True, label[a]
            for a in wave:
                for y, w in arcs[a]:
                    if inside[y] and not big[y] and label[a]+w < trial[y]:
                        trial[y] = label[a]+w
            ok = True
            for a in wave:
                for y, w in arcs[a]:
                    if not big[y] and (inside[y] or not done[y]):
                        old = trial[y] if inside[y] else label[y]
                        if trial[a]+w < old:
                            ok = False
            if ok:
                stats.committed += 1
                for a in wave:
                    stats.revised += int(trial[a] < label[a])
                    label[a] = trial[a]
            else:
                stats.rolled += 1
            for a in wave:
                inside[a] = False
        for a in wave:
            for y, w in arcs[a]:
                if big[y] and not done[y] and label[a]+w < label[y]:
                    label[y] = label[a]+w
                    heap.offer(y, label[y])
    seq.extend(x for x in roots if not done[x])
    group = [[] for _ in range(n)]
    for v, r in enumerate(owner):
        if r != v:
            group[r].append(v)
    for x in seq:
        stats.order.append(x)
        stats.order.extend(group[x])
    assert b*len(stats.heavy) <= stats.mass
    return [label[owner[v]]+delta[v] for v in range(n)], stats


def relax(g, d):
    a = list(d)
    for x, row in enumerate(g):
        for y, w in row:
            p = d[x]+w
            if p < a[y]:
                a[y] = p
    return a


def forward(g, f, order, heavy=(), fan=8):
    """Use one scan in root expansion order and one cheap extra hop."""
    d = list(f)
    for x in order:
        for y, w in g[x]:
            p = d[x]+w
            if p < d[y]:
                d[y] = p
            if len(g[y]) <= fan:
                for z, c in g[y]:
                    if d[y]+c < d[z]:
                        d[z] = d[y]+c
    return d


def replay(g, f, order, heavy=()):
    """Scan once in the proposed order. Allow each earlier row one revisit."""
    d = list(f)
    scanned, spent, wait = [False]*len(g), [False]*len(g), [False]*len(g)
    for x in heavy:
        wait[x] = True
    for start in order:
        if scanned[start]:
            continue
        todo = [start]
        scanned[start] = True
        for x in todo:
            for y, w in g[x]:
                t = d[x]+w
                if t < d[y]:
                    d[y] = t
                    if not scanned[y] and not wait[y]:
                        scanned[y] = True
                        todo.append(y)
                    elif scanned[y] and not spent[y]:
                        spent[y] = True
                        todo.append(y)
    return d


def repair(g, upper):
    """Dijkstra on the remaining strict improvements. Return deletion count."""
    d = list(upper)
    heap = FibHeap(len(g))
    popped = 0

    def scan(x, z):
        for y, w in g[x]:
            t = z+w
            if t < d[y]:
                d[y] = t
                heap.offer(y, t)

    for x, z in enumerate(upper):
        scan(x, z)
    while heap:
        z, x = heap.pop()
        popped += 1
        scan(x, z)
    assert popped <= len(g)
    return d, popped


def prepare(n, edges, seeds, upper):
    edges = list(edges)
    assert len(seeds) == n and all(w >= 0 for _, _, w in edges)
    comp = components(n, [(x, y, w) for x, y, w in edges if not 0 < w])
    adj, estimates = [[] for _ in range(n)], [None]*n
    for x, y, w in edges:
        if comp[x] != comp[y]:
            adj[comp[x]].append((comp[y], w))
    for starts in (seeds, upper):
        if starts is None:
            continue
        for x, t in enumerate(starts):
            y = comp[x]
            if t is not None and (estimates[y] is None or t < estimates[y]):
                estimates[y] = t
    order = [x for x, t in enumerate(estimates) if t is not None]
    for x in order:
        for y, w in adj[x]:
            if estimates[y] is None:
                estimates[y] = estimates[x]+w
                order.append(y)
    ids = [None]*n
    for i, x in enumerate(order):
        ids[x] = i
    g = [[(ids[y], w) for y, w in adj[x]] for x in order]
    return g, [estimates[x] for x in order], [ids[x] for x in comp]


def solve(n, edges, seeds, upper=None, passes=None, threshold=None, postprocess=replay):
    """Optional upper entries are extra starts, e.g. known walk costs."""
    g, d, ids = prepare(n, edges, seeds, upper)
    history = []
    h = max(len(g).bit_length(), 1)
    limit = h if passes is None else passes
    remaining = 4*(sum(map(len,g))+len(g)*(h+1)) if passes is None else None
    for _ in range(limit):
        if remaining is not None and remaining <= 0:
            break
        try:
            v, work = propose(g, d, threshold, budget=remaining)
        except Exceeded:
            break
        history.append((len(work.heavy), len(work.light), work.extracted, work.joins))
        if remaining is not None:
            remaining -= work.mass+work.joins+h*len(work.heavy)
        post = postprocess(g, v, work.order, work.heavy)
        d = relax(g, post)
        if d == post:
            return [None if x is None else d[x] for x in ids], history, 0
    d, count = repair(g, d)
    return [None if x is None else d[x] for x in ids], history, count
