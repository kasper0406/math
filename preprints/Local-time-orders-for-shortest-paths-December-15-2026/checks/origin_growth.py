"""Capped propagation along permanent parents, then settlement from a few roots.
Input g is indexed by vertex. All arc weights are nonnegative. a is finite.
"""
from dataclasses import dataclass, field

from origin_order import plan
from merge_repair import prepare, relax, repair


@dataclass
class Work:
    scans: int = 0
    touches: int = 0
    finish: int = 0
    clashes: int = 0
    deferred: int = 0
    starts: list = field(default_factory=list)
    debt: list = field(default_factory=list)
    proofs: list = field(default_factory=list)
    offers: int = 0
    active_tails: int = 0
    sizes: list = field(default_factory=list)
    light: int = 0
    sorted_count: int = 0
    barriers: int = 0
    overflow: int = 0
    local: int = 0


def rising(g,a):
    indeg = [0]*len(g)
    for x,row in enumerate(g):
        for y,w in row:
            if a[x] < a[y]:
                indeg[y] += 1
    q = [x for x,v in enumerate(indeg) if not v]
    for x in q:
        for y,w in g[x]:
            if a[x] < a[y]:
                indeg[y] -= 1
                if not indeg[y]:
                    q.append(y)
    assert len(q) == len(g)
    return q


def trial(g,a,cap=1,order=None,audit=False,threshold=None,blocked=None):
    """Cap limits scans of each vertex, independently of other vertices."""
    assert cap >= 0
    n = len(g)
    parent = [None]*n
    issued = [0]*n
    stopped = [False]*n
    last = list(a)
    agenda = rising(g,a) if order is None else order
    if audit:
        log = [[] for _ in a]
        assert sorted(agenda) == list(range(n))
    work = Work()

    def grow(r,final,barriers=None):
        todo = [(r,a[r])]
        for x,t in todo:
            if barriers is not None and barriers[x]:
                continue
            if not final:
                if issued[x] >= cap:
                    stopped[x] = True
                    work.deferred += 1
                    continue
                assert not issued[x] or t < last[x]
                issued[x] += 1
                work.scans += 1
                work.touches += 1+len(g[x])
                if audit:
                    log[x].append(r)
            else:
                work.finish += 1+len(g[x])
            last[x] = t
            for i,(y,w) in enumerate(g[x]):
                if parent[y] is None:
                    if not t+w < a[y]:
                        continue
                    assert y != r
                    if issued[y]:
                        work.clashes += 1
                    parent[y] = (x,i)
                if parent[y] == (x,i):
                    todo.append((y,t+w))

    for r in (agenda if cap else ()):
        if parent[r] is None and any(parent[y] is None and a[r]+w < a[y] for y,w in g[r]):
            work.starts.append(r)
            grow(r,False)

    # Reprice simultaneously over the whole forest. Group unpaid offers by root.
    owner = list(range(n))
    f = list(a)
    q = [x for x in range(n) if parent[x] is None]
    offset = [0]*n
    rows = [[] for _ in a]
    owes = [False]*n
    first = [None]*n
    for x in q:
        hit = False
        for i,(y,w) in enumerate(g[x]):
            if parent[y] == (x,i):
                f[y] = f[x]+w
                offset[y] = offset[x]+w
                assert f[y] < a[y]
                owner[y] = owner[x]
                q.append(y)
            if parent[y] is None:
                rows[owner[x]].append((y,offset[x]+w,a[y]))
            if parent[y] is None and f[x]+w < a[y]:
                work.offers += 1
                owes[owner[x]] = True
                first[owner[x]] = x
                hit = True
        work.active_tails += int(hit)
    assert len(q) == n
    work.debt = [r for r in range(n) if owes[r]]
    if audit:
        active = {x:i for i,x in enumerate(work.starts)}
        for r in work.debt:
            if not cap:
                continue
            z = first[r]
            path = []
            while z != r:
                path.append(z)
                z = parent[z][0]
            path.append(r)
            path.reverse()
            barrier = next(v for v in path if stopped[v])
            # It may have been stopped multiple times, always strictly after
            # cap earlier visits. The final root lies above every such origin.
            origins = [r]+list(reversed(log[barrier]))
            at = {x:i for i,x in enumerate(path)}
            for u,v in zip(origins,origins[1:]):
                assert at[u] < at[v] and active[u] > active[v] and a[u] < a[v]
                t = a[u]
                for x in path[at[u]+1:at[v]+1]:
                    p,i = parent[x]
                    t += g[p][i][1]
                    assert t < a[x]
            work.proofs.append((path,origins))

    # A light wave may stop inside an old component at its root.
    if threshold is None:
        threshold = len(work.debt).bit_length()
    light,heavy,work.sizes,barriers = plan(rows,a,work.debt,threshold,audit,blocked)
    work.light,work.overflow = len(light),len(heavy)
    work.barriers = sum(barriers)
    last = f
    completed = []
    for r in light:
        if parent[r] is None:
            grow(r,True,barriers)
            completed.append(r)
    assert all(parent[r] is None for r in completed)

    # Reprice every old tree including the descendants of a barrier.
    q = [x for x in range(n) if parent[x] is None]
    owes = [False]*n
    for r in q:
        owner[r],f[r] = r,a[r]
    for x in q:
        for i,(y,w) in enumerate(g[x]):
            if parent[y] == (x,i):
                f[y] = f[x]+w
                owner[y] = owner[x]
                q.append(y)
            if parent[y] is None and f[x]+w < a[y]:
                owes[owner[x]] = True
    assert len(q) == n
    left = [x for x in range(n) if owes[x]]
    if audit:
        charged = set(heavy) | {owner[x] for x in range(n) if barriers[x]}
        assert set(left) <= charged
    work.local = len(completed)
    work.sorted_count = len(left)
    assert len(left) <= min(len(work.debt),work.overflow+work.barriers)
    left.sort(key=a.__getitem__)
    for r in left:
        if parent[r] is None:
            grow(r,True)
    assert work.finish <= 2*(n+sum(map(len,g)))
    if audit:
        for x,row in enumerate(g):
            for i,(y,w) in enumerate(row):
                if parent[y] == (x,i):
                    assert f[x]+w == f[y] < a[y]
                if f[x]+w < f[y]:
                    assert parent[y] is not None
    return f,work


def solve(n,edges,seeds,upper=None,cap=1,audit=False):
    g,a,ids = prepare(n,edges,seeds,upper)
    n = len(g)
    volume = n+sum(map(len,g))
    budget = 4*(volume+n*max(1,n.bit_length()))
    history = []
    while budget > 0:
        f,work = trial(g,a,cap,audit=audit)
        k = work.sorted_count
        budget -= volume+work.touches+sum(work.sizes)+k*k.bit_length()
        history.append((work.touches,k))
        a = relax(g,f)
        if a == f:
            return [None if x is None else a[x] for x in ids],history,0
    a,pops = repair(g,a)
    return [None if x is None else a[x] for x in ids],history,pops
