"""Online exact offsets on nonnegative graphs. No contraction or acyclicity needed."""
from bisect import bisect_left
from dataclasses import dataclass, field

from learn_slots import Key
from walk_windows import heap_finish


@dataclass
class Work:
    misses: list = field(default_factory=list)
    sends: int = 0
    arcs: int = 0
    retreats: int = 0
    heap: bool = False


def solve_points(n, edges, seeds, h, *, fallback=True):
    """h is one arbitrary forecast per vertex. None in seeds means no start."""
    if not (n > 0 and n == len(seeds) == len(h)):
        raise ValueError("Invalid input lengths")
    edges = list(edges)
    adj = [[] for _ in range(n)]
    for x, y, w in edges:
        if w < 0:
            raise ValueError("Negative weight")
        adj[x].append((y,w))
    a, d = list(seeds), [None]*n
    pos = [0]*n
    known, ready = [], []
    waiting = [False]*n
    work = Work()

    def improves(v):
        return a[v] is not None and (d[v] is None or a[v] < d[v])

    def matched(v):
        # pos[v] counts offsets strictly below the current best offer minus h[v].
        return (improves(v) and pos[v] < len(known) and
                not Key(a[v],h[v]) < known[pos[v]])

    while True:
        while ready:
            x = ready.pop()
            waiting[x] = False
            if not matched(x):
                continue
            d[x] = a[x]
            work.sends += 1
            for y, w in adj[x]:
                work.arcs += 1
                t = d[x]+w
                if a[y] is None or t < a[y]:
                    a[y] = t
                    while pos[y] and not known[pos[y]-1] < Key(t,h[y]):
                        pos[y] -= 1
                        work.retreats += 1
                    if not waiting[y] and matched(y):
                        waiting[y] = True
                        ready.append(y)
        v = min((x for x in range(n) if improves(x)), key=a.__getitem__, default=None)
        if v is None:
            return d, work
        work.misses.append((v,a[v]))
        if fallback and (n+len(edges))*len(work.misses) > n*n.bit_length()+len(edges):
            return heap_finish(n,edges,seeds,False,work)
        offset = Key(a[v], h[v])
        known.insert(bisect_left(known, offset), offset)
        for x in range(n):
            if a[x] is None or offset < Key(a[x],h[x]):
                pos[x] += 1
            if matched(x):
                waiting[x] = True
                ready.append(x)
