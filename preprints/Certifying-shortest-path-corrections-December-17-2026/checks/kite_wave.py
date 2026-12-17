"""Collective certification and local correction budgets for indexed SSSP.

Directed nonnegative lengths, one price per vertex or a single source.
Cost operations in the solver are addition and comparison. Price(p,q) stores p-q.
"""
from dataclasses import dataclass
from support import Price, by_price, check, components, initial
from merge_repair import repair


ZERO = Price(0)


def minus(x, y):
    return Price(x.p+y.q, x.q+y.p)


@dataclass
class Work:
    volume: int = 0
    phases: int = 0
    marks: int = 0
    depth: int = 0
    spill: int = 0
    downgrades: int = 0
    scans: int = 0
    retired: int = 0
    kept: int = 0
    peak: int = 0
    ordered: int = 0
    fallback: int = 0
    visits: int = 0
    window_mass: int = 0


def collective(g, u, lo):
    """lo consists of formal differences. u consists of ordinary prices."""
    n = len(g)
    adj = [[] for _ in g]
    blocked = [False]*n
    for x,row in enumerate(g):
        for y,w in row:
            if lo[x]+w < Price(u[y]):
                adj[x].append((y,w))
            if u[x]+w < u[y]:
                blocked[y] = True
    q = [x for x in range(n) if blocked[x]]
    for x in q:
        for y,_ in adj[x]:
            if not blocked[y]:
                blocked[y] = True
                q.append(y)
    return blocked,adj


def territory(rows, roots, mode, st):
    """Forward hop cells. Rows contain (head, length, nonnegative slack)."""
    n = len(rows)
    owner = [-1]*n
    level = [-1]*n
    q = roots[:]
    cuts = [[] for _ in rows]
    for r in roots:
        owner[r],level[r] = r,0
        cuts[r].append(ZERO)
    for x in q:
        r = owner[x]
        k = level[x]+1
        for y,_,s in rows[x]:
            if owner[y]<0:
                owner[y],level[y] = r,k
                q.append(y)
                if k==len(cuts[r]):
                    cuts[r].append(s)
            if owner[y]==r and level[y]==k:
                cuts[r][k] = min(cuts[r][k],s)
    low = [ZERO]*n
    for r in roots:
        line = cuts[r]
        st.depth = max(st.depth,len(line)-1)
        for j in range(1,len(line)):
            line[j] = line[j]+line[j-1]
    for x in q:
        low[x] = cuts[owner[x]][level[x]]
    if mode!="menu":
        return owner,q,low

    # Permit the cheapest path that increases level at each step, or
    # one exception, or the cut bound. Repair infeasibility locally.
    first = [None]*n
    for x in roots:
        first[x] = ZERO
    for x in q:
        for y,_,s in rows[x]:
            if owner[x]==owner[y] and level[x]<level[y]:
                t = first[x]+s
                if first[y] is None or t<first[y]:
                    first[y] = t
    one = first[:]
    for x in q:
        for y,_,s in rows[x]:
            if owner[x]==owner[y]:
                one[y] = min(one[y],first[x]+s)
    for x in q:
        for y,_,s in rows[x]:
            if owner[x]==owner[y] and level[x]<level[y]:
                one[y] = min(one[y],one[x]+s)
    a = first[:]
    todo = q[:]
    for x in todo:
        st.scans += len(rows[x])
        for y,_,s in rows[x]:
            if owner[x]!=owner[y]:
                continue
            t = a[x]+s
            if t<a[y]:
                a[y] = one[y] if one[y]<=t else low[y]
                assert low[y]<=a[y]<=t
                todo.append(y)
                st.downgrades += 1
    assert len(todo)<=3*len(q)
    return owner,q,a


def reduce(g, u, mode, st, audit=False):
    """Freeze u for this phase. Return reduced arcs, improved starts, floors."""
    n = len(g)
    a = u[:]
    for x,row in enumerate(g):
        for y,w in row:
            a[y] = min(a[y],u[x]+w)
    roots = [y for y in range(n) if a[y]<u[y]]
    st.marks += len(roots)
    if not roots:
        return [[] for _ in g],a,[Price(t) for t in a]
    beta = min(a[y] for y in roots)
    rows = [[] for _ in g]
    for x,row in enumerate(g):
        if beta<u[x]:
            for y,w in row:
                if beta+w<u[y]:
                    rows[x].append((y,w,max(ZERO,Price(u[x]+w,u[y]))))
    gamma = [Price(u[x],a[x]) for x in range(n)]
    owner,q,paid = territory(rows,roots,mode,st)
    leak = [ZERO]*n
    if mode=="total":
        leak = gamma[:]
    elif mode!="raw":
        for x in q:
            r = owner[x]
            for y,w,s in rows[x]:
                if r!=owner[y]:
                    leak[r] = max(leak[r],minus(gamma[r],paid[x]+s))
                elif audit:
                    assert paid[y]<=paid[x]+s
    total = sum((leak[r] for r in roots),ZERO)
    st.spill += sum(ZERO<leak[r] for r in roots)
    floor = [Price(t) for t in u]
    kept = [[] for _ in g]
    for x in q:
        r = owner[x]
        bonus = ZERO
        if mode=="raw":
            bound = Price(u[x],beta)
        else:
            bonus = max(ZERO,minus(gamma[r],paid[x]+leak[r]))
            bound = total+bonus
        floor[x] = max(Price(min(u[x],beta)),minus(Price(u[x]),bound))
        for y,w,s in rows[x]:
            # On the last step into a strictly improved head y, the simple
            # prefix cannot have earned the bonus from a prior visit to y.
            cap = bound
            if mode!="raw" and a[y]<u[y]:
                cap = minus(total,leak[y])
                if r!=y:
                    cap = cap+bonus
            if Price(u[x]+w,a[y])<cap and floor[x]+w<Price(a[y]):
                kept[x].append((y,w))
    return kept,a,floor


def greedy(g, a):
    """Push each violated head once, including all newly reached heads."""
    queued = [False]*len(g)
    q = []
    for x,row in enumerate(g):
        for y,w in row:
            if a[x]+w<a[y] and not queued[x]:
                queued[x] = True
                q.append(x)
    for x in q:
        for y,w in g[x]:
            if a[x]+w<a[y]:
                a[y] = a[x]+w
                if not queued[y]:
                    queued[y] = True
                    q.append(y)
    return bool(q)


def relay(g,a,fresh):
    """Try cheap departures and arrivals. Optionally skip discovered destinations
    when computing the cheapest departure, once at the start of each row."""
    incoming = [None]*len(g)
    for row in g:
        for y,w in row:
            if incoming[y] is None or w<incoming[y]:
                incoming[y] = w
    low = min(a)
    seen = [v==low for v in a]
    q = [x for x in range(len(g)) if seen[x]]
    for x in q:
        depart = min((w for y,w in g[x] if not fresh or not seen[y]),default=None)
        for y,w in g[x]:
            if (depart is None or depart<w) and incoming[y]<w:
                continue
            a[y] = min(a[y],a[x]+w)
            if not seen[y]:
                seen[y] = True
                q.append(y)


def leading(g, a, st, wave):
    """Keep the previous front until offers from the new one have arrived."""
    b = min(a)
    seen = [t==b for t in a]
    q = [x for x,t in enumerate(a) if t==b]
    if wave=="single":
        for x in q:
            for y,w in g[x]:
                a[y] = min(a[y],a[x]+w)
                if not seen[y]:
                    seen[y] = True
                    q.append(y)
        assert len(q)==len(g)
        return
    prev = []
    while q:
        window = prev+q
        st.visits += len(window)
        st.window_mass += sum(1+len(g[x]) for x in window)
        for _ in range(3):
            for x in window:
                for y,w in g[x]:
                    if a[x]+w<a[y]:
                        a[y] = a[x]+w
        nxt = []
        for x in window:
            for y,w in g[x]:
                if not seen[y] and a[x]+w<=a[y]:
                    seen[y] = True
                    nxt.append(y)
        prev,q = q,nxt
    if wave in ("adaptive","relay","fresh"):
        # Compare adjacent estimates only. No ranking of independent sites.
        for x in by_price(g,a):
            for y,w in g[x]:
                a[y] = min(a[y],a[x]+w)
        if wave in ("relay","fresh"):
            relay(g,a,wave=="fresh")


def batch(g, u, mode, st, credit, depth, audit, wave):
    mass = len(g)+sum(map(len,g))
    assert st.volume+mass<=credit
    st.volume += mass
    st.phases += 1
    kept,a,lo = reduce(g,u,mode,st,audit)
    if audit:
        from cases import oracle
        def exact(rows,z):
            return oracle(len(rows),[(x,y,w) for x,row in enumerate(rows)
                                     for y,w in row],z)
        truth = exact(g,u)
        assert all(lo[x]<=Price(t) for x,t in enumerate(truth))
        assert exact(kept,a)==truth
    blocked,adj = collective(kept,a,lo)
    st.retired += len(g)-sum(blocked)
    if audit:
        assert all(blocked[x] or truth[x]==a[x] for x in range(len(g)))
    if not any(blocked):
        return a
    # A certified tail can still improve a marked head. Apply its offer now.
    arcs = []
    for x,row in enumerate(adj):
        for y,w in row:
            if blocked[x]:
                assert blocked[y]
                arcs.append((x,y,w))
            elif blocked[y]:
                a[y] = min(a[y],a[x]+w)
    st.kept += len(arcs)
    n = len(g)
    ids = components(n,arcs)
    vertices = [[] for _ in g]
    index = [0]*n
    inside = [[] for _ in g]
    out = [[] for _ in g]
    indeg = [0]*n
    for x in range(n):
        if blocked[x]:
            i = ids[x]
            index[x] = len(vertices[i])
            vertices[i].append(x)
    for x,y,w in arcs:
        i,j = ids[x],ids[y]
        if i==j:
            inside[i].append((index[x],index[y],w))
        else:
            out[i].append((x,y,w))
            indeg[j] += 1
    q = [i for i in range(n) if vertices[i] and not indeg[i]]
    for i in q:
        part = vertices[i]
        st.peak = max(st.peak,len(part))
        if len(part)>1:
            h = [[] for x in part]
            for x,y,w in inside[i]:
                h[x].append((y,w))
            prices = [a[x] for x in part]
            if wave!="none":
                leading(h,prices,st,wave)
            if greedy(h,prices) and any(prices[x]+w<prices[y] for x,y,w in inside[i]):
                if depth and st.volume+len(part)+len(inside[i])<=credit:
                    prices = batch(h,prices,mode,st,credit,depth-1,audit,wave)
                else:
                    prices,count = repair(h,prices)
                    st.ordered += count
                    st.fallback += len(part)
            for x,t in zip(part,prices):
                a[x] = t
        for x,y,w in out[i]:
            a[y] = min(a[y],a[x]+w)
            j = ids[y]
            indeg[j] -= 1
            if not indeg[j]:
                q.append(j)
    assert sum(len(vertices[i]) for i in q)==sum(blocked)
    if audit:
        assert a==truth
    return a


def solve(n,edges,source=0,*,starts=None,mode="menu",budget=6,audit=False,wave="fresh"):
    """Return indexed distances and counters. None denotes unreachable."""
    assert mode in ("raw","total","layers","menu") and budget>=1
    assert wave in ("none","single","pair","adaptive","relay","fresh")
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        assert 0<=w
        if x!=y:
            g[x].append((y,w))
    s = list(starts) if starts is not None else [0 if x==source else None for x in range(n)]
    u = initial(g,s)
    sites = [x for x in range(n) if u[x] is not None]
    pos = [-1]*n
    for j,x in enumerate(sites):
        pos[x] = j
    h = [[(pos[y],w) for y,w in g[x]] for x in sites]
    st = Work()
    credit = budget*(len(h)+sum(map(len,h)))
    d = batch(h,[u[x] for x in sites],mode,st,credit,len(h).bit_length(),audit,wave)
    for x,t in zip(sites,d):
        u[x] = t
    assert st.volume<=credit and st.scans<=3*st.volume and st.ordered<=st.fallback<=len(sites)
    assert st.window_mass<=2*st.volume
    if audit:
        check(g,s,u)
    return u,st
