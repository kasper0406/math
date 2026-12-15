"""Local updates raced against price placement for directed seeded distances.

The single-component solver assumes strong connectivity. The outer solver
computes that decomposition. No arithmetic on the bits of real costs.
"""
from relay_waves import rows, spread, place, work, better, join
from window_reduction import by_components, two_via_one


def lift(g,a,p,low,costs):
    # A breadth-first tree on the support. Edge tolls are nonnegative,
    # for example 2a for every tree edge. The tree only supplies clock hints.
    n = len(g)
    adj = [[] for _ in g]
    for x,row in enumerate(g):
        for y,w in row:
            adj[x].append(y)
            adj[y].append(x)
    par = [None]*n
    par[0] = 0
    queue = [0]
    toll = [0]*n
    for x in queue:
        for y in adj[x]:
            if par[y] is None:
                par[y] = x
                toll[y] = a+a if costs is None else costs(x,y)
                if toll[y]<0:
                    raise ValueError("negative clock toll")
                queue.append(y)
    assert len(queue)==n
    f = p[:]
    for x in reversed(queue[1:]):
        if f[x] is not None:
            z = f[x]+toll[x]
            if better(z,f[par[x]]):
                f[par[x]] = z
    assert f[0] is not None
    for x in queue[1:]:
        z = f[par[x]]+toll[x]
        if better(z,f[x]):
            f[x] = z
    assert f[low]==p[low]
    return f,queue,par


def search(t,guess,grid):
    """Yield once per comparison. Return the cell floor by galloping."""
    i = guess
    yield
    if t<grid[i]:
        step = 1
        while i-step>0:
            yield
            if grid[i-step]<=t:
                break
            step *= 2
        l,r = max(0,i-step),i
    else:
        step = 1
        while i+step<len(grid)-1:
            yield
            if t<grid[i+step]:
                break
            step *= 2
        l,r = i,min(len(grid)-1,i+step)
    while l+1<r:
        m = (l+r)//2
        yield
        if t<grid[m]:
            r = m
        else:
            l = m
    assert grid[l]<=t<grid[r]
    return l


class Meter:
    def __init__(self,t,i,grid,st):
        self.cursor = search(t,i,grid)
        self.st = st
        self.slot = None

    def __call__(self,k):
        for _ in range(k):
            self.st.lookups += 1
            try:
                next(self.cursor)
            except StopIteration as e:
                self.slot = e.value
                return True
        return False


def locate(t,i,grid,st):
    meter = Meter(t,i,grid,st)
    while not meter(1):
        pass
    return meter.slot


def warmup(g,d,p,policy):
    """Retain all finite seeds. Perform the requested acyclic passes.
    The return vector is a set of starts sufficient to finish, possibly empty.
    """
    base = d[:] if 'clock' in policy else None
    n = len(g)
    roots = [x for x,t in enumerate(p) if t is not None and t<d[x]]
    for x in roots:
        d[x] = p[x]
    for name in policy:
        if name=="bfs":
            h = [n]*n
            order = roots[:]
            for x in order:
                h[x] = 0
            for x in order:
                for y,_ in g[x]:
                    if h[y]==n:
                        h[y] = h[x]+1
                        order.append(y)
            for x in order:
                for y,w in g[x]:
                    if h[x]<h[y] and d[x]+w<d[y]:
                        d[y] = d[x]+w
        else:
            assert name in ("clock","price")
            h = base if name=="clock" else d[:]
            deg = [0]*n
            for x,row in enumerate(g):
                for y,w in row:
                    if h[x]<h[y]:
                        deg[y] += 1
            q = [x for x in range(n) if not deg[x]]
            for x in q:
                for y,w in g[x]:
                    if h[x]<h[y]:
                        if d[x]+w<d[y]:
                            d[y] = d[x]+w
                        deg[y] -= 1
                        if not deg[y]:
                            q.append(y)
            assert len(q)==n
    ask = [None]*n
    for x,row in enumerate(g):
        for y,w in row:
            t = d[x]+w
            if t<d[y] and better(t,ask[y]):
                ask[y] = t
    return ask


def budget(n,m):
    depth = 1
    k = n
    while k>1:
        k = (k-1).bit_length()
        depth += 1
    return 4*depth*(n+m)


def component(n,edges,seeds,st=None,*,costs=None,glue=True,mode="race",
              audit=None,cap=True,warm=(),limit=None):
    """One SCC with at least one finite initial price."""
    g,a = rows(n,edges)
    if st is None:
        st = work(n)
    allowance = budget(n,len(edges)) if limit is None else limit
    if mode not in ("race","lookup","waves"):
        raise ValueError("unknown probe mode")
    low = min((x for x,t in enumerate(seeds) if t is not None),key=seeds.__getitem__)
    grid = [seeds[low]]
    for _ in range(2*n):
        grid.append(grid[-1]+a)
    p = [z if z is not None and z<grid[-1] else None for z in seeds]
    f,queue,par = lift(g,a,p,low,costs)
    idx = [0]*n
    initial = [[] for _ in range(2*n)]
    admitted = [None]*n
    for x in queue:
        if f[x]<grid[-1]:
            idx[x] = locate(f[x],idx[par[x]],grid,st)
        else:
            idx[x] = len(grid)-1
        if cap and st.lookups>allowance:
            from interval_seeds import one_range
            st.fallback = True
            return one_range(n,edges,seeds)[0]
        if p[x] is not None and p[x]<f[x]+a:
            # At most the next cell if the gap is positive.
            i = idx[x]+int(p[x]>=grid[idx[x]+1])
            initial[i].append((x,p[x]))
            admitted[x] = p[x]
            st.admitted += 1
    d = [None]*n
    spread(g,d,a,grid[0],initial,st)
    assert all(t is not None and t<grid[-1] for t in d)
    st.base_scans += n
    ask = warmup(g,d,p,warm) if warm else p
    hidden = [[(x,z)] for x,z in enumerate(ask) if z is not None and z<d[x]]
    st.hidden += len(hidden)
    if not hidden:
        return d
    blocks = join(g,a,hidden) if glue else hidden
    st.clusters += len(blocks)
    late = [[] for _ in range(2*n)]
    any_late = False
    if audit is not None:
        audit(d,admitted,None,None)
    for block in blocks:
        if not any(z<d[x] for x,z in block):
            continue
        x,t = min(block,key=lambda pair:pair[1])
        meter = Meter(t,idx[x],grid,st)
        # Run the local solve with one lookup tick per charged row unit.
        if mode=="lookup":
            while not meter(1):
                pass
            done = None
        else:
            base,bins = place(block,a,st)
            done = spread(g,d,a,base,bins,st,meter if mode=="race" else None)
        st.probes += 1
        if done is None:
            # Index the whole stream by walking from the found cell.
            assert meter.slot is not None
            j = meter.slot
            for y,z in block:
                while z<grid[j]:
                    st.shifts += 1
                    j -= 1
                while z>=grid[j+1]:
                    st.shifts += 1
                    j += 1
                late[j].append((y,z))
                any_late = True
            st.slots += 1
        else:
            st.completed += 1
            for y,z in block:
                admitted[y] = z
        if audit is not None:
            audit(d,admitted,block,done)
        if cap and (st.lookups>allowance or st.volume>2*allowance):
            from interval_seeds import one_range
            st.fallback = True
            return one_range(n,edges,seeds)[0]
    if any_late:
        st.final_scans += len(spread(g,d,a,grid[0],late,st))
    return d


def solve(n,edges,seeds,**options):
    rows(n,edges)
    def one(size,e,p):
        return component(size,e,p,**options)
    return by_components(n,edges,seeds,one)


def two(n,edges,**options):
    return two_via_one(n,edges,lambda s,e,c: component(s,e,c,**options))[0]
