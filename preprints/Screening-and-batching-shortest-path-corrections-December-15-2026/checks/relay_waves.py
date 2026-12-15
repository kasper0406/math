"""Exact waves on directed graphs with edge lengths in [a,2a].
All comparisons of costs use only addition and order. The unit a is positive.
"""
from dataclasses import dataclass, field
from walk_align import circuits


@dataclass
class Work:
    groups: int = 0
    walks: int = 0
    changes: int = 0
    volume: int = 0
    shifts: int = 0
    ticks: int = 0
    lookups: int = 0
    fallback: bool = False
    hidden: int = 0
    clusters: int = 0
    completed: int = 0
    undone: int = 0
    probes: int = 0
    base_scans: int = 0
    final_scans: int = 0
    admitted: int = 0
    slots: int = 0
    visits: list = field(default_factory=list)


def better(t,z):
    return z is None or t<z


def rows(n,edges):
    g = [[] for _ in range(n)]
    a = min((w for _,_,w in edges),default=1)
    if a<=0:
        raise ValueError("positive lengths required")
    for x,y,w in edges:
        if w>a+a:
            raise ValueError("need a common factor-two band")
        if x!=y:
            g[x].append((y,w))
    return g,a


def spread(g,d,a,start,bins,st,meter=None):
    """Scan bins in price order. Entries in one bin cannot improve each other.
    Start from barrier prices or the results of earlier waves, mutate d in place.
    Return the changed indices or None for a rolled-back trial.
    """
    st.groups += 1
    changed = []
    save = []
    left = start
    for i,proposals in enumerate(bins):
        end = left+a
        after = end+a
        st.ticks += 1
        todo = []
        for x,t in proposals:
            assert left<=t<end
            if better(t,d[x]):
                # The only price in this interval is one put there by a proposal,
                # unless the old price was itself inside it. Use a flag.
                if not st.pending[x]:
                    if meter is not None:
                        save.append((x,d[x]))
                    st.pending[x] = True
                    todo.append(x)
                d[x] = t
        for x in todo:
            if meter is not None and meter(1+len(g[x])):
                for y,z in save:
                    d[y] = z
                    st.pending[y] = False
                st.undone += len(save)
                return None
            st.pending[x] = False
            changed.append(x)
            st.visits[x] += 1
            st.changes += 1
            st.volume += 1+len(g[x])
            for y,w in g[x]:
                t = d[x]+w
                if better(t,d[y]):
                    j = i+1+int(t>=after)
                    while len(bins)<=j:
                        bins.append([])
                    bins[j].append((y,t))
        left = end
    return changed


def work(n):
    st = Work(visits=[0]*n)
    st.pending = [False]*n
    return st


def place(items,a,st):
    """Place a stream by walking the cell boundaries. Each item is (vertex,price)."""
    base = min(t for _,t in items)
    ends = [base+a]
    index = 0
    bins = [[] for _ in ends]
    for x,t in items:
        assert base<=t
        while index and t<ends[index-1]:
            index -= 1
            st.shifts += 1
        while t>=ends[index]:
            index += 1
            st.shifts += 1
            if index==len(ends):
                ends.append(ends[-1]+a)
                bins.append([])
        bins[index].append((x,t))
    return base,bins


def prepare(n,edges,seeds):
    """Freeze the rows of an edge-disjoint family of joined directed circuits."""
    g,a = rows(n,edges)
    tours,order = circuits(n,edges)
    on = [False]*n
    for tour in tours:
        for x in tour:
            on[x] = True
    raw = list(seeds)
    for x in order:
        if on[x] or raw[x] is None:
            continue
        for y,w in g[x]:
            p = raw[x]+w
            if better(p,raw[y]):
                raw[y] = p
    streams = []
    for tour in tours:
        j = min((i for i,x in enumerate(tour) if raw[x] is not None),
                key=lambda i:raw[tour[i]],default=None)
        if j is None:
            continue
        z = raw[tour[j]]
        stream = []
        for i in range(len(tour)):
            x = tour[(i+j)%len(tour)]
            if raw[x] is not None and raw[x]<z:
                z = raw[x]
            stream.append((x,z))
            z += a+a
        streams.append(stream)
    return g,a,raw,streams


def finish(raw,d):
    return [p if z is None or (p is not None and p<z) else z for z,p in zip(d,raw)]


def join(g,a,streams,bound=2):
    """Join streams through close site prices. Return depth-first walks of items.
    Keep one representative occurrence per vertex for the cross-links.
    """
    items = []
    adj = []
    rep = [None]*len(g)
    for stream in streams:
        first = len(items)
        for x,t in stream:
            i = len(items)
            items.append((x,t))
            adj.append([])
            if rep[x] is None or t<items[rep[x]][1]:
                rep[x] = i
            if i>first:
                adj[i].append(i-1)
                adj[i-1].append(i)
    delta = 0
    for _ in range(bound):
        delta += a
    for x,row in enumerate(g):
        i = rep[x]
        if i is None:
            continue
        u = items[i][1]
        for y,w in row:
            j = rep[y]
            if j is None:
                continue
            v = items[j][1]
            if u<=v+delta and v<=u+delta:
                adj[i].append(j)
                adj[j].append(i)
    result = []
    seen = [False]*len(items)
    for r in range(len(items)):
        if seen[r]:
            continue
        walk = [items[r]]
        seen[r] = True
        stack = [(r,iter(adj[r]))]
        while stack:
            x,cursor = stack[-1]
            y = next(cursor,None)
            if y is None:
                stack.pop()
                if stack:
                    walk.append(items[stack[-1][0]])
            elif not seen[y]:
                seen[y] = True
                walk.append(items[y])
                stack.append((y,iter(adj[y])))
        result.append(walk)
    return result


def waves(n,edges,seeds,*,glue=True,order=None,rng=None,history=None,cap=True):
    """Incrementally add streams of starts to the full unchanged graph.
    If order is supplied it is a permutation of stream indices.
    """
    g,a,raw,streams = prepare(n,edges,seeds)
    st = work(n)
    st.walks = len(streams)
    if glue:
        streams = join(g,a,streams)
    if order is not None:
        assert sorted(order)==list(range(len(streams)))
        streams = [streams[j] for j in order]
    if rng is not None:
        rng.shuffle(streams)
    d = [None]*n
    from relay_lift import budget
    threshold = budget(n,len(edges))
    for group in streams:
        base,bins = place(group,a,st)
        spread(g,d,a,base,bins,st)
        if history is not None:
            history.append(d[:])
        if cap and st.volume>threshold:
            from interval_seeds import one_range
            st.fallback = True
            return one_range(n,edges,seeds)[0],st
    return finish(raw,d),st
