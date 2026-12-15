"""An ordinal forecast sensitive to small changes in remote launch edges."""
from delayed_rows import solve


def light_then_exit(n, edges, source=0):
    """Minimum light-only cost, then one arbitrary arc. O(m+n) time."""
    a = min((w for x,y,w in edges if w>0),default=1)
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if 0 < w <= a+a:
            g[x].append((y,w))
    # No inspection of weight bits. A light arc advances one or two cells.
    steps = [0]
    for _ in range(2*n+2):
        steps.append(steps[-1]+a)
    slots = [[] for _ in range(2*n)]
    slots[0].append((source,0))
    done = [False]*n
    d = [None]*n
    for j,row in enumerate(slots):
        batch = []
        for x,t in row:
            if done[x]:
                continue
            if d[x] is None:
                batch.append(x)
            if d[x] is None or t < d[x]:
                d[x] = t
        for x in batch:
            done[x] = True
        for x in batch:
            for y,w in g[x]:
                if not done[y]:
                    cost = d[x]+w
                    cell = j+1+int(cost >= steps[j+2])
                    if cell < len(slots):
                        slots[cell].append((y,cost))
    guess = list(d)
    for x,y,w in edges:
        if d[x] is not None and (guess[y] is None or d[x]+w < guess[y]):
            guess[y] = d[x]+w
    return guess


def projected(n,edges,source=0,*,audit=False,cap=True):
    s = [None]*n
    s[source] = 0
    return solve(n,edges,s,forecast=light_then_exit(n,edges,source),audit=audit,cap=cap)


def priority_guess(n,edges,seeds,*,one=False):
    """Expand first visits from violated heads. At each row, visit one
    cheapest improving new target first. Then finish that row in input order.
    With one=True start only at the cheapest improved head and leave
    the other tentative improvements open for discovery.
    One simultaneous pass on all arcs supplies the final forecast.
    """
    from delayed_rows import tree
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        g[x].append((y,w))
    a = tree(g,seeds)
    guess = list(a)
    for x,y,w in edges:
        if a[x] is not None and a[x]+w < guess[y]:
            guess[y] = a[x]+w
    seen = [guess[x] != a[x] for x in range(n)]
    pending = [x for x in range(n) if seen[x]]
    if one and pending:
        root = min(pending,key=guess.__getitem__)
        pending = [root]
        seen = [x == root for x in range(n)]
    while pending:
        x = pending.pop()
        if type(x) is tuple:
            u,y,w = x
            if seen[y] or guess[u]+w >= guess[y]:
                continue
            seen[y] = True
            guess[y] = guess[u]+w
            pending.append(y)
            continue
        lead = None
        for y,w in reversed(g[x]):
            if not seen[y] and guess[x]+w < guess[y]:
                pending.append((x,y,w))
                if lead is None or w <= lead[2]:
                    lead = (x,y,w)
        if lead is not None:
            pending.append(lead)
    result = list(guess)
    for x,y,w in edges:
        if guess[x] is not None and guess[x]+w < result[y]:
            result[y] = guess[x]+w
    return result


def priority(n,edges,seeds,*,audit=False,cap=True):
    return solve(n,edges,seeds,forecast=priority_guess(n,edges,seeds),audit=audit,cap=cap)
