"""An exact indexed solver using simultaneous tree growth and bulk deletion.

Input vertices are 0,...,n-1. Real costs support comparison and addition.
The proposal routine expects finite upper labels. The solve wrapper handles
zero cycles, unreachable vertices and exact fallback.
"""
from dataclasses import dataclass, field

from merge_repair import Exceeded, prepare, relax, repair, replay


@dataclass
class Work:
    listed: list = field(default_factory=list)
    removed: list = field(default_factory=list)
    pieces: list = field(default_factory=list)
    edges: list = field(default_factory=list)
    visits: int = 0
    links: int = 0
    slots: int = 0
    shifted: int = 0
    ranks: int = 0
    final_order: list = field(default_factory=list)
    order: list = field(default_factory=list)

    def cost(self):
        return self.visits + self.links + self.slots + self.shifted


class Node:
    """The priority is length minus the frozen estimate at the destination."""
    __slots__ = ("u", "v", "weight", "length", "extra", "kids")

    def __init__(self, x, y, w):
        self.u, self.v, self.weight = x, y, w
        self.length = w
        self.extra = 0
        self.kids = []

    def translate(self, shift):
        self.length = self.length+shift
        self.extra = self.extra+shift


def normalize(pool, bound, a, work):
    """Combine equal binomial ranks. bound counts original entries, not live ones."""
    rows = [None]*bound.bit_length()
    work.slots += len(rows)
    for x in pool:
        while rows[len(x.kids)] is not None:
            i = len(x.kids)
            y, rows[i] = rows[i], None
            if y.length+a[x.v] < x.length+a[y.v]:
                x, y = y, x
            # New children owe no old shift. Save it for the older children.
            x.kids.append((y, x.extra))
            x.extra = 0
            work.links += 1
        rows[len(x.kids)] = x
    return [x for x in rows if x is not None]


def propose(g, a, *, stop=None, trace=False, budget=None):
    """One trial. A finite list a, one upper bound per vertex, is required."""
    n = len(g)
    work = Work()
    size = list(map(len,g))
    heaps = [normalize([Node(u,v,w) for v,w in row],size[u],a,work)
             for u,row in enumerate(g)]
    marked = [False]*n
    parent = [None]*n
    absorbed = [[] for _ in range(n)]
    pending = list(range(n))
    cap = n//max(1,n.bit_length()) if stop is None else stop
    assert cap >= 0

    def send(r, price, todo, final):
        # Remove every eligible event, regardless of earlier claims.
        pool = heaps[r]
        keep = []
        work.pieces[-1] += 1
        while pool:
            z = pool.pop()
            work.visits += 1
            q = price+z.length
            y = z.v
            if not q < a[y]:
                if not final:
                    keep.append(z)
                continue
            work.removed[-1] += 1
            work.ranks += len(z.kids)
            if trace:
                work.edges[-1].append((z.u,y,z.weight))
            carry = z.extra
            for child, before in reversed(z.kids):
                child.translate(carry)
                pool.append(child)
                carry = carry+before
            if parent[y] is not None:
                continue
            assert y != r
            parent[y] = z.u, z.weight
            if not final:
                absorbed[r].append((y,z.length))
            if final or not marked[y]:
                todo.append((y,q))
        heaps[r] = keep

    while len(pending) > cap:
        work.listed.append(len(pending))
        work.removed.append(0)
        work.pieces.append(0)
        if trace:
            work.edges.append([])
        for x in pending:
            marked[x] = True
        for x in pending:
            todo = [(x,a[x])]
            for v, t in todo:
                send(v,t,todo,False)

        nxt = []
        touched = 0
        for x in pending:
            if parent[x] is not None:
                continue
            parts, pool = [(x,0)], []
            total = tickets = 0
            for y, t in parts:
                touched += 1
                tickets += int(marked[y])
                total += size[y]
                for h in heaps[y]:
                    h.translate(t)
                    pool.append(h)
                    work.shifted += 1
                heaps[y] = []
                for z, c in absorbed[y]:
                    parts.append((z,t+c))
                absorbed[y].clear()
            size[x] = total
            heaps[x] = normalize(pool,total,a,work)
            if tickets >= 2 and any(a[x]+h.length < a[h.v] for h in heaps[x]):
                nxt.append(x)
        assert touched == work.pieces[-1] and 2*len(nxt) <= len(pending)
        for x in pending:
            marked[x] = False
        pending = nxt
        if budget is not None and work.cost() > budget:
            raise Exceeded

    work.listed.append(len(pending))
    work.removed.append(0)
    work.pieces.append(0)
    if trace:
        work.edges.append([])
    pending.sort(key=a.__getitem__)
    for x in pending:
        if parent[x] is not None:
            continue
        work.final_order.append(x)
        todo = [(x,a[x])]
        for v, t in todo:
            send(v,t,todo,True)

    f, children = list(a), [[] for _ in a]
    for v, e in enumerate(parent):
        if e is None:
            work.order.append(v)
        else:
            children[e[0]].append((v,e[1]))
    for x in work.order:
        for y,w in children[x]:
            f[y] = f[x]+w
            assert f[y] < a[y]
            work.order.append(y)
    assert len(work.order) == n
    return f, work


def forward(g, a):
    """Solve the DAG of strictly increasing estimates. No global sorting."""
    deg = [0]*len(g)
    for x,row in enumerate(g):
        for y,w in row:
            if a[x] < a[y]:
                deg[y] += 1
    q = [x for x,v in enumerate(deg) if v == 0]
    f = list(a)
    for x in q:
        for y,w in g[x]:
            if a[x] < a[y]:
                if f[x]+w < f[y]:
                    f[y] = f[x]+w
                deg[y] -= 1
                if deg[y] == 0:
                    q.append(y)
    assert len(q) == len(g)
    return f


def solve(n, edges, seeds, upper=None, passes=None, revisit=True, warm=True):
    """Finite entries of upper act as additional starts, e.g. walk lengths."""
    g, a, ids = prepare(n, edges, seeds, upper)
    history = []
    if warm:
        a = forward(g,a)
        if relax(g,a) == a:
            return [None if x is None else a[x] for x in ids], history, 0
    m, v = sum(map(len,g)), len(g)
    limit = max(v.bit_length(), 1) if passes is None else passes
    budget = 4*(m + v*(limit+1))
    for _ in range(limit):
        if passes is None and budget <= 0:
            break
        try:
            f, stats = propose(g,a,budget=budget if passes is None else None)
        except Exceeded:
            break
        history.append((stats.listed, stats.removed, stats.cost()))
        budget -= m+v+stats.cost()
        if revisit:
            f = replay(g,f,stats.order)
        a = relax(g,f)
        if a == f:
            return [None if x is None else a[x] for x in ids], history, 0
    a, count = repair(g,a)
    return [None if x is None else a[x] for x in ids], history, count
