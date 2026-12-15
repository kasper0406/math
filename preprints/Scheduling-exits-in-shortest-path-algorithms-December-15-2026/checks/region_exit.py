"""Exact source distances with arbitrary arcs outside a local solver.

For each region, store one queue key. Forward distances for an entry
are paid only on extraction. Reverse labels predict the next exit cost.
"""
from dataclasses import dataclass, field
from clock_queues import FibHeap
from walk_align import solve as local_solve, Work


@dataclass
class Stats:
    visits: list = field(default_factory=list)
    trace: list = field(default_factory=list)
    local: Work = field(default_factory=Work)
    inspected: int = 0
    sent: int = 0
    offers: int = 0


def solve(n, inside, outside, seeds, groups=None, *, local=None, audit=False):
    """Regions have integer names 0..n-1. Outside arcs can stay in a region.

    local(size,internal_arcs,seeds) computes seeded distances, also in reverse.
    Default expects one positive factor-two range per region.
    """
    if groups is None:
        groups = [0]*n
    if n < 1 or len(groups) != n or len(seeds) != n:
        raise ValueError("invalid input sizes")
    if any(w < 0 for _,_,w in inside) or any(w < 0 for _,_,w in outside):
        raise ValueError("nonnegative lengths required")
    st = Stats()
    if local is None:
        def local(k, e, c):
            return local_solve(k, e, c, work=st.local)
    verts = [[] for _ in range(n)]
    idx = []
    for x, r in enumerate(groups):
        idx.append(len(verts[r]))
        verts[r].append(x)
    regions = [r for r in range(n) if verts[r]]
    st.visits = [0]*n
    internal = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for x,y,w in inside:
        r = groups[x]
        assert groups[y] == r
        internal[r].append((idx[x],idx[y],w))
        rev[r].append((idx[y],idx[x],w))
    exits = [[] for _ in range(n)]
    toll = [None]*n
    for x,y,w in outside:
        exits[x].append((y,w))
        if toll[x] is None or w < toll[x]:
            toll[x] = w
    q = FibHeap(n)
    incoming = list(seeds)
    price = [None]*n

    def offer(x):
        if incoming[x] is None or price[x] is None:
            return
        r = groups[x]
        z = incoming[x]+price[x]
        if q.handle[r] is None or z < q.handle[r].key:
            q.offer(r,z)
            st.offers += 1

    def refresh(r):
        members = verts[r]
        if any(toll[x] is not None for x in members):
            st.inspected += len(members)+len(rev[r])
            p = local(len(members),rev[r],[toll[x] for x in members])
            for x, z in zip(members,p):
                price[x] = z
                offer(x)
        else:
            for x in members:
                price[x] = None

    def forward(r):
        st.inspected += len(verts[r])+len(internal[r])
        return local(len(verts[r]), internal[r], [incoming[x] for x in verts[r]])

    if audit:
        from graph_tools import oracle
        ref = oracle(n, inside+outside, seeds)
        last = [None]*n
    for r in regions:
        refresh(r)
    while q:
        t, r = q.pop()
        assert not st.trace or t >= st.trace[-1][0]
        st.visits[r] += 1
        d = forward(r)
        ready = [x for x in verts[r] if toll[x] is not None
                 and d[idx[x]] is not None and d[idx[x]] <= t]
        witness = next(x for x in ready if d[idx[x]]+toll[x] == t)
        if audit:
            assert t == min(ref[x]+toll[x] for x in range(n)
                            if toll[x] is not None and ref[x] is not None)
            assert all(d[idx[x]] == ref[x] for x in ready)
            assert all(x in ready for x in verts[r] if toll[x] is not None
                       and ref[x] is not None and ref[x] < t)
            assert last[r] is None or last[r] <= ref[witness]
            last[r] = t
        st.trace.append((t,r,witness,ready))
        for x in ready:
            toll[x] = None
        # Ignore the old reverse labels on arcs back into the same group.
        for x in ready:
            for y,w in exits[x]:
                st.sent += 1
                value = d[idx[x]]+w
                if incoming[y] is None or value < incoming[y]:
                    incoming[y] = value
                    if groups[y] != r:
                        offer(y)
        refresh(r)
    out = [None]*n
    for r in regions:
        for x,c in zip(verts[r],forward(r)):
            out[x] = c
    if audit:
        assert out == ref
        assert all(toll[x] is None or ref[x] is None for x in range(n))
    return out,st


def first_band(n, edges, seeds, *, audit=False):
    """No partition advice. Zero arcs and long arcs stay outside."""
    a = min((w for _,_,w in edges if w > 0), default=1)
    inside, outside = [], []
    for x,y,w in edges:
        (inside if 0 < w <= a+a else outside).append((x,y,w))
    return solve(n,inside,outside,seeds,audit=audit)
