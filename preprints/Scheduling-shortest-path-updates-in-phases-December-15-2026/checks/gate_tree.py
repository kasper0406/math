"""Batched price decreases along a successor map.

The index uses at most 3n slots. Each batch traverses at most 3k slots
in the acyclic case, where k is the number of strictly changed answers.
Cycles can use a second traversal. Only comparison and addition on costs.
"""
from dataclasses import dataclass, field
from delayed_rows import tree, repair


def improves(c,old):
    return old is None or c < old


class Cell:
    __slots__ = ("vertex","depth","up","next","value","lift")

    def __init__(self,x,d,p):
        self.vertex = x
        self.depth = d
        self.up = p
        self.next = None
        self.value = None
        self.lift = None


class Index:
    """One free arc per tail, or None. A batch mutates the vector d in place.
    All entries of d must already be closed under the free arcs at batch start.
    +infinity is represented by None. An offer is a pair (vertex, finite cost).
    """
    def __init__(self,f):
        n = len(f)
        children = [[] for _ in f]
        deg = [0]*n
        self.cut = [None]*n
        for e in f:
            if e is not None:
                if e[1] < 0:
                    raise ValueError("nonnegative lengths required")
                deg[e[0]] += 1
        q = [x for x in range(n) if deg[x]==0]
        for x in q:
            if f[x] is not None:
                y = f[x][0]
                deg[y] -= 1
                if not deg[y]:
                    q.append(y)
        for x in range(n):
            if deg[x]:
                self.cut[x] = f[x]
                y = x
                while deg[y]:
                    deg[y] = 0
                    y = f[y][0]
        walk = []
        self.base = [None]*n
        for x,e in enumerate(f):
            if e is None or self.cut[x] is not None:
                walk.append(x)
                self.base[x] = Cell(x,0,None)
            else:
                children[e[0]].append(x)
        for x in walk:
            for y in children[x]:
                self.base[y] = Cell(y,self.base[x].depth+1,(self.base[x],f[y][1]))
                walk.append(y)
        assert len(walk)==n
        # A slot at the next level is made only as an ancestor of
        # a current odd slot. Equivalently it has a long enough descendant.
        level = self.base[:]
        self.slots = n
        while level:
            nxt = []
            for v in level:
                if v.depth%2:
                    u = v.up[0]
                    if u.next is None:
                        u.next = Cell(u.vertex,u.depth//2,None)
                        u.next.lift = u
                        nxt.append(u.next)
            for u in nxt:
                if u.depth:
                    a,w = u.lift.up
                    b,z = a.up
                    assert b.next is not None
                    u.up = b.next,w+z
            self.slots += len(nxt)
            level = nxt
        assert self.slots <= 3*n
        self.seen = [False]*n
        self.sizes = []

    def _level(self,d,seeds):
        # Aggregate proposals on the odd positions first, then even.
        rows = []
        def put(v,z):
            if improves(z,d[v.vertex]) and improves(z,v.value):
                if v.value is None:
                    rows.append(v)
                v.value = z
        for v,z in seeds:
            put(v,z)
        if not rows:
            return []
        at = len(self.sizes)
        self.sizes.append(0)
        for v in rows:
            if v.depth%2:
                p,w = v.up
                put(p,v.value+w)
        enters = []
        for v in rows:
            if v.depth and not v.depth%2:
                t,w = v.up
                p,r = t.up
                z = v.value+w+r
                if improves(z,d[p.vertex]):
                    enters.append((p.next,z))
        if enters:
            for v,z in self._level(d,enters):
                put(v.lift,z)
        for v in rows:
            if v.depth and not v.depth%2:
                p,w = v.up
                put(p,v.value+w)
        result = [(v,v.value) for v in rows]
        for v in rows:
            v.value = None
        self.sizes[at] = len(rows)
        return result

    def batch(self,d,offers):
        self.sizes = []
        fresh = []
        for i in range(2):
            wave = self._level(d,[(self.base[x],z) for x,z in offers])
            offers = []
            for v,z in wave:
                x = v.vertex
                assert improves(z,d[x])
                d[x] = z
                if not self.seen[x]:
                    fresh.append(x)
                    self.seen[x] = True
                if i==0 and self.cut[x] is not None:
                    y,w = self.cut[x]
                    offers.append((y,z+w))
            if not offers:
                break
        for x in fresh:
            self.seen[x] = False
        assert sum(self.sizes)<=6*len(fresh)
        return fresh


@dataclass
class Work:
    volume: int = 0
    slots: int = 0
    cells: int = 0
    visits: list = field(default_factory=list)
    groups: list = field(default_factory=list)
    fallback: bool = False
    pops: int = 0


def threads(g,a):
    """Start at strict violations. Follow cheapest arcs to unseen vertices with no lower initial cost."""
    roots = [y for x,row in enumerate(g) if a[x] is not None
             for y,w in row if a[x]+w < a[y]]
    seen = [False]*len(g)
    free = [None]*len(g)
    for x in roots+list(range(len(g))):
        while not seen[x]:
            seen[x] = True
            i = min((i for i,(y,w) in enumerate(g[x]) if not seen[y] and a[x] is not None and a[x]<=a[y]),
                    key=lambda i:g[x][i][1],default=None)
            if i is None:
                break
            free[x] = i
            x = g[x][i][0]
    return free


def solve(n,edges,seeds,*,free=None,cap=True,history=None):
    """Charge all but one arc per tail. Default to paths from strict violations.
    free[x] is a local outgoing-row index, or None to charge every arc.
    """
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w < 0:
            raise ValueError("negative length")
        g[x].append((y,w))
    a = tree(g,seeds)
    if free is None:
        free = threads(g,a)
    f = [None if j is None else g[x][j] for x,j in enumerate(free)]
    ix = Index(f)
    d = [None]*n
    st = Work(visits=[0]*n,slots=ix.slots)
    budget = 3*(n+len(edges))+n*n.bit_length()
    asks = [(x,z) for x,z in enumerate(a) if z is not None]
    while asks:
        changed = ix.batch(d,asks)
        if not changed:
            break
        st.cells += sum(ix.sizes)
        st.groups.append(len(changed))
        if history is not None:
            history.append(d.copy())
        asks = []
        for x in changed:
            st.visits[x] += 1
            st.volume += 1+len(g[x])
            if cap and st.volume>budget:
                repair(g,d,st)
                return d,st
            for i,(y,w) in enumerate(g[x]):
                if i != free[x] and improves(d[x]+w,d[y]):
                    asks.append((y,d[x]+w))
    return d,st
