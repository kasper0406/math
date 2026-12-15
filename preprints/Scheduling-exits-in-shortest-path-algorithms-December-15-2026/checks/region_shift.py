"""An automatically chosen feasible potential for a first-band solve.

Only operations on weights here are comparison and addition. A formal
difference still needs just two real registers. Reconstruct actual lengths
via tight arcs so the return value is in the original cost representation.
"""
from functools import total_ordering
from region_exit import solve


@total_ordering
class Pair:
    __slots__ = ("hi","lo")

    def __init__(self,hi,lo=0):
        self.hi,self.lo = hi,lo

    def __add__(self,z):
        if isinstance(z,Pair):
            return Pair(self.hi+z.hi,self.lo+z.lo)
        return Pair(self.hi+z,self.lo)

    __radd__ = __add__

    def __eq__(self,z):
        if isinstance(z,Pair):
            return self.hi+z.lo == z.hi+self.lo
        return z is not None and self.hi == z+self.lo

    def __lt__(self,z):
        if isinstance(z,Pair):
            return self.hi+z.lo < z.hi+self.lo
        return self.hi < z+self.lo


def floors(n,edges,seeds,width,probe=False):
    adj = [[] for _ in range(n)]
    for x,y,w in edges:
        if w <= width:
            adj[x].append(y)
            adj[y].append(x)
    comp = [-1]*n
    for root in range(n):
        if comp[root] != -1:
            continue
        comp[root] = root
        line = [root]
        for x in line:
            for y in adj[x]:
                if comp[y] == -1:
                    line.append(y)
                    comp[y] = root
    h = [None]*n
    for y,c in enumerate(seeds):
        r = comp[y]
        if c is not None and (h[r] is None or c < h[r]):
            h[r] = c
    if probe:
        # Give all cheap connections cost zero in both directions. Use
        # only minimum-hop routes, accepting their values after verification.
        nxt = [[] for _ in range(n)]
        for x,y,w in edges:
            if comp[x] != comp[y]:
                nxt[comp[x]].append((comp[y],w))
        dist = list(h)
        depth = [0 if c is not None else -1 for c in h]
        q = [v for v in range(n) if h[v] is not None]
        for x in q:
            for y,w in nxt[x]:
                if depth[y] < 0:
                    depth[y] = depth[x]+1
                    q.append(y)
                if depth[y] == depth[x]+1:
                    z = dist[x]+w
                    if dist[y] is None or z < dist[y]:
                        dist[y] = z
        if all(dist[y] <= dist[x]+w for x in q for y,w in nxt[x]):
            # Incoming arcs from an unreachable component must remain
            # feasible. One common high value suffices on all of them.
            high = max((dist[x] for x in q),default=0)
            return [dist[k] if dist[k] is not None else high for k in comp]
    for x,y,w in edges:
        r = comp[y]
        if r != comp[x] and (h[r] is None or w < h[r]):
            h[r] = w
    return [h[k] if h[k] is not None else 0 for k in comp]


def shifted(n,edges,seeds,*,audit=False,probe=False):
    if any(c is not None and c < 0 for c in seeds):
        raise ValueError("use nonnegative entries")
    a = min((w for _,_,w in edges if w > 0),default=1)
    h = floors(n,edges,seeds,a+a+a+a,probe)
    inside,outside = [],[]
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        g[x].append((y,w))
        cost = Pair(h[x]+w,h[y])
        assert cost >= 0
        if 0 < w <= a+a:
            assert h[x] == h[y]
            inside.append((x,y,w))
        else:
            outside.append((x,y,cost))
    init = [None if c is None else Pair(c,h[x]) for x,c in enumerate(seeds)]
    d,st = solve(n,inside,outside,init,audit=audit)
    out = [None]*n
    roots = []
    for x,c in enumerate(init):
        if c is not None and d[x] == c:
            roots.append(x)
            out[x] = seeds[x]
    for x in roots:
        for y,w in g[x]:
            if out[y] is None and d[y] is not None and out[x]+w == d[y]+h[y]:
                roots.append(y)
                out[y] = out[x]+w
    assert all((c is None and out[x] is None) or
               (c is not None and c+h[x] == out[x]) for x,c in enumerate(d))
    if audit:
        from graph_tools import oracle
        assert out == oracle(n,edges,seeds)
    return out,st
