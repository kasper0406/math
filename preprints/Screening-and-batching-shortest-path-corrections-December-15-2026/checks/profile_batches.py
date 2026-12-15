"""Exact seeded distances by threshold batches and a sparse topological scan.

Real keys use only addition and comparison. Integer addresses are separate.
Requires Python 3.10+ and the local clock_queues.py.
"""
from dataclasses import dataclass, field

from clock_queues import FibHeap, _detach, _link


@dataclass
class Work:
    groups: list = field(default_factory=list)
    first: int = 0
    arcs: int = 0
    updates: int = 0
    links: int = 0
    cuts: int = 0
    touches: int = 0
    marks: int = 0


class Offset:
    """Compare x-y and p-q without subtracting. A null x means -infinity."""
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x, self.y = x, y

    def __lt__(self, other):
        if self.x is None:
            return other.x is not None
        return other.x is not None and self.x+other.y < other.x+self.y


def ring(head):
    if head is not None:
        a = head
        while True:
            yield a
            a = a.right
            if a is head:
                break


class BatchHeap(FibHeap):
    """Report a threshold prefix. Delete an arbitrary set at end of batch."""

    def __init__(self, n):
        super().__init__(n)
        self.touches = 0

    def below(self, limit):
        todo = list(ring(self.best))
        while todo:
            a = todo.pop()
            self.touches += 1
            if a.key < limit:
                yield a.v
                todo.extend(ring(a.child))

    def discard(self, vertices):
        # Cut below nonselected parents. Entire selected subtrees may stay
        # attached. Selected nodes are now closed under taking parents.
        for x in vertices:
            self.offer(x, Offset(None, None))
        slots = [None]*(2*self.size.bit_length()+2)
        todo = list(ring(self.best))
        self.best = None
        self.size -= len(vertices)
        while todo:
            a = todo.pop()
            self.touches += 1
            a.left = a.right = a
            if a.key.x is None:
                todo.extend(ring(a.child))
                a.child = a.parent = None
                self.handle[a.v] = None
                continue
            a.parent, a.mark = None, False
            while slots[a.degree] is not None:
                b = slots[a.degree]
                slots[a.degree] = None
                if b.key < a.key:
                    a, b = b, a
                b.parent = a
                a.child = _link(a.child, b)
                a.degree += 1
                self.links += 1
            slots[a.degree] = a
        for a in slots:
            if a is not None:
                self._root(a)
        assert all(self.handle[x] is None for x in vertices)
        assert (self.size == 0) == (self.best is None)


class Agenda:
    """Newly ready ranks lie to the right of the scan position."""
    def __init__(self, n, work):
        self.base = 1 << (n-1).bit_length()
        self.stamp = [0]*(self.base*2)
        self.now = 0
        self.work = work

    def add(self, rank):
        assert rank > self.last
        i = rank+self.base
        while i and self.stamp[i] != self.now:
            self.work.marks += 1
            self.stamp[i] = self.now
            i //= 2

    def start(self):
        self.last = -1
        self.now += 1

    def scan(self):
        todo = [1]
        while todo:
            i = todo.pop()
            if self.stamp[i] != self.now:
                continue
            if i < self.base:
                # The right tag is read at pop, after possible discoveries
                # from the left subtree.
                todo.append(2*i+1)
                todo.append(2*i)
            else:
                self.last = i-self.base
                yield self.last


def order_by_arcs(g, use):
    deg = [0]*len(g)
    for x,row in enumerate(g):
        for y,w in row:
            if use(x,y,w):
                deg[y] += 1
    order = [x for x,c in enumerate(deg) if not c]
    for x in order:
        for y,w in g[x]:
            if use(x,y,w):
                deg[y] -= 1
                if not deg[y]:
                    order.append(y)
    if len(order) != len(g):
        raise ValueError("arcs required to be forward contain a cycle")
    return order


def horizons(g, low, order):
    """Maximum feasible profile for a fixed order. None means +infinity."""
    n = len(g)
    where = [None]*n
    for i,x in enumerate(order):
        if i >= n or where[x] is not None:
            raise ValueError("invalid permutation")
        where[x] = i
    if len(order) != n:
        raise ValueError("incomplete order")
    high = [None]*n

    def offer(y,z):
        if high[y] is None or z < high[y]:
            high[y] = z

    for x,row in enumerate(g):
        for y,w in row:
            if where[y] <= where[x]:
                offer(y,low[x]+w)
    for x in order:
        if high[x] is not None:
            for y,w in g[x]:
                if where[x] < where[y]:
                    offer(y,high[x]+w)
    return high


def solve(n, edges, seeds, low=None, *, width=None, order=None, high=None, audit=False):
    """Return exact distances and counters. Missing starts are None.

    Supply at most one of a uniform width, an order, or a finite upper
    profile. Without these, order the zero-slack arcs topologically.
    The start and arc lengths must be nonnegative and low must be feasible.
    Contract zero-length directed cycles before using this entry point.
    """
    if n < 1 or len(seeds) != n or sum(x is not None for x in (width,order,high)) > 1:
        raise ValueError("invalid size, seeds or profile options")
    if low is None:
        low = [0]*n
    if len(low) != n or any(z is not None and (z < 0 or z < low[x]) for x,z in enumerate(seeds)):
        raise ValueError("invalid initial costs")
    g = [[] for _ in range(n)]
    # Use a finite ceiling above all finite shortest path costs and labels.
    cap = 1
    for x,z in enumerate(seeds):
        if z is not None:
            cap += z
        if low[x] > 0:
            cap += low[x]
    for x,y,w in edges:
        if w < 0 or low[x]+w < low[y]:
            raise ValueError("negative length or infeasible labels")
        cap += w
        g[x].append((y,w))
    if width is not None:
        high = [z+width for z in low]
    if high is not None:
        if len(high) != n:
            raise ValueError("wrong profile size")
        order = order_by_arcs(g, lambda x,y,w: low[x]+w < high[y])
    else:
        if order is None:
            order = order_by_arcs(g, lambda x,y,w: low[x]+w == low[y])
        high = [cap if z is None else min(cap,z) for z in horizons(g,low,order)]
    if any(v <= u for u,v in zip(low,high)):
        raise ValueError("nonpositive margin or backward tight edge")
    if any(high[x]+w < high[y] for x,row in enumerate(g) for y,w in row):
        raise ValueError("infeasible upper profile")
    rank = [None]*n
    for i,x in enumerate(order):
        rank[x] = i

    work = Work()
    active = Agenda(n,work)
    times, ready = BatchHeap(n), BatchHeap(n)
    out = [None]*n
    cost = list(seeds)
    for x,z in enumerate(cost):
        if z is not None:
            times.offer(x,Offset(z,low[x]))
            ready.offer(x,Offset(z,high[x]))
    if audit:
        from cycle_check import oracle
        ref = oracle(n,edges,seeds)
    while times:
        pivot = times.best.key
        active.start()
        for x in ready.below(pivot):
            active.add(rank[x])
            work.first += 1
        done = []
        if audit:
            expected = {x for x,z in enumerate(ref)
                        if z is not None and out[x] is None and Offset(z,high[x]) < pivot}
            assert all(z is None or out[x] is not None or not Offset(z,low[x]) < pivot
                       for x,z in enumerate(ref))
        for i in active.scan():
            x = order[i]
            z = cost[x]
            assert z is not None and out[x] is None and Offset(z,high[x]) < pivot
            done.append(x)
            out[x] = z
            if audit:
                assert z == ref[x]
            for y,w in g[x]:
                work.arcs += 1
                if out[y] is not None:
                    continue
                new = z+w
                if cost[y] is not None and cost[y] <= new:
                    continue
                cost[y] = new
                work.updates += 1
                times.offer(y,Offset(new,low[y]))
                temp = Offset(new,high[y])
                ready.offer(y,temp)
                if temp < pivot:
                    assert low[x]+w < high[y] and rank[y] > i
                    active.add(rank[y])
        assert done
        if audit:
            assert set(done) == expected
        work.groups.append(len(done))
        times.discard(done)
        ready.discard(done)
    assert not ready
    if audit:
        assert out == ref
    work.links = times.links+ready.links
    work.cuts = times.cuts+ready.cuts
    work.touches = times.touches+ready.touches
    return out, work


def distances(n, edges, source=0, *, audit=False):
    """General nonnegative inputs, including zero cycles, with a default plan."""
    from walk_windows import components
    if n < 1 or not 0 <= source < n:
        raise ValueError("invalid graph or source")
    zero = [(u,v,w) for u,v,w in edges if w == 0]
    group = components(n,zero)
    roots = [x for x in range(n) if group[x] == x]
    index = [0]*n
    for i,x in enumerate(roots):
        index[x] = i
    ids = [index[x] for x in group]
    if any(w < 0 for _,_,w in edges):
        raise ValueError("negative length")
    arcs = [(ids[u],ids[v],w) for u,v,w in edges if ids[u] != ids[v]]
    seeds = [None]*len(roots)
    seeds[ids[source]] = 0
    d,stats = solve(len(roots),arcs,seeds,audit=audit)
    return [d[x] for x in ids],stats
