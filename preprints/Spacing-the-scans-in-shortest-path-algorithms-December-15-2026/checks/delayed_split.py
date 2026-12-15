"""Separate a fast part of each row with zero-length relays.
The input to each new relay has the same initial walk cost as its owner.
"""
from delayed_rows import solve, tree


def split(n,edges,seeds,first,*,height=None,cap=True,audit=False,warm=True):
    """first[x] gives an edge index for fast delivery, or None.
    Original vertices carry the selected arc and an arc to their relay.
    """
    g = [[] for _ in range(n)]
    sub = []
    rest = [[] for _ in range(n)]
    for j,(x,y,w) in enumerate(edges):
        g[x].append((y,w))
        if first[x] == j:
            sub.append((x,y,w))
        else:
            rest[x].append((y,w))
    a = tree(g,seeds)
    b = list(a if warm else seeds)
    for x,row in enumerate(rest):
        if row:
            v = len(b)
            b.append(a[x] if warm else None)
            sub.append((x,v,0))
            sub.extend((v,y,w) for y,w in row)
    h = None if height is None else list(height)+[height[x] for x in range(n) if rest[x]]
    d,st = solve(len(b),sub,b,height=h,cap=cap,audit=audit,warm=warm)
    return d[:n],st
