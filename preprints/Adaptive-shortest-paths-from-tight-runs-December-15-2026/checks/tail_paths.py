"""Query-tail paths for the fixed DAG of a directed cycle search.

The min-cost flow uses only integers derived from vertex counts, never
the real edge keys. Each augmentation runs a bounded integer bucket scan.
"""


def cover(n, fixed, targets, limit, topo):
    """Cover distinct marked vertices with at most limit chains, or fail."""
    mark = [False]*n
    for v in targets:
        mark[v] = True
    need = sum(mark)
    if not need:
        return []
    limit = min(limit,need)
    if limit <= 0:
        return None
    s,t = 2*n,2*n+1
    adj = [[] for _ in range(t+1)]
    forward = [[] for _ in adj]

    def edge(x,y,c,w=0):
        a,b = [y,c,w,None],[x,0,-w,None]
        a[3],b[3] = b,a
        adj[x].append(a)
        adj[y].append(b)
        forward[x].append(a)

    for v in range(n):
        edge(s,2*v,limit+1)
        edge(2*v,2*v+1,limit+1)
        if mark[v]:
            edge(2*v,2*v+1,1,-1)
        edge(2*v+1,t,limit+1)
    for x,y in fixed:
        edge(2*x+1,2*y,limit+1)
    order = topo(n,fixed)
    assert len(order) == n
    pi = [0]*(t+1)
    for u in order:
        for x in (2*u,2*u+1):
            for y,_,w,_ in forward[x]:
                pi[y] = min(pi[y],pi[x]+w)
    cost = 0
    for used in range(1,limit+1):
        # Every vertex has a zero-cost path from s using unsaturated
        # bypass arcs. True reduced distances are therefore at most n.
        bucket = [[] for _ in range(n+1)]
        dist = [n+1]*(t+1)
        prev = [None]*(t+1)
        dist[s] = 0
        bucket[0].append(s)
        for i,row in enumerate(bucket):
            for x in row:
                if dist[x] != i:
                    continue
                for a in adj[x]:
                    y,c,w,_ = a
                    if c:
                        j = i+w+pi[x]-pi[y]
                        assert i <= j
                        if j < dist[y]:
                            dist[y],prev[y] = j,a
                            bucket[j].append(y)
        for x in range(t+1):
            pi[x] += dist[x]
            assert -n <= pi[x] <= 0
        cost += pi[t]
        x = t
        while x != s:
            a = prev[x]
            a[1] -= 1
            a[3][1] += 1
            x = a[3][0]
        if cost == -need:
            paths = []
            for _ in range(used):
                row = []
                x = s
                while x != t:
                    a = next(a for a in forward[x] if a[3][1])
                    a[3][1] -= 1
                    if a[2] == -1:
                        row.append(x//2)
                    x = a[0]
                if row:
                    paths.append(row)
            return paths
    return None


def project(n, fixed, query, chains, topo):
    """Retain each tail once and give each remaining arc a fresh head."""
    marked = [False]*n
    for x,_,_ in query:
        marked[x] = True
    live = [[v for v in path if marked[v]] for path in chains]
    live = [path for path in live if path]
    ids = [-1]*n
    count = 0
    arcs,small = [],[]
    for path in live:
        row = []
        for v in path:
            assert ids[v] == -1
            ids[v] = count
            row.append(count)
            count += 1
        small.append(row)
        arcs.extend(zip(row,row[1:]))
    assert sum(marked) == count
    out = [[] for _ in range(n)]
    for x,y in fixed:
        out[x].append(y)
    order = topo(n,fixed)
    assert len(order) == n
    for path in live:
        first = [count]*n
        for v in path:
            first[v] = ids[v]
        for x in reversed(order):
            for y in out[x]:
                first[x] = min(first[x],first[y])
        for i,(_,y,_) in enumerate(query):
            if first[y] < count:
                arcs.append((count+i,first[y]))
    return count+len(query),arcs,[(ids[x],count+i,e) for i,(x,_,e) in enumerate(query)],small


def finish(n,fixed,query,upper,work,limit,topo,select):
    """On the first successful cover, halve the remaining arc count repeatedly."""
    for side in ('tails','heads'):
        if side == 'heads':
            fixed = [(y,x) for x,y in fixed]
            query = [(y,x,e) for x,y,e in query]
        chains = cover(n,fixed,(x for x,_,_ in query),limit,topo)
        if chains is not None:
            break
    else:
        return False,None
    work.side,work.width = side,len(chains)
    while query:
        n,fixed,query,chains = project(n,fixed,query,chains,topo)
        work.projected.append((n,len(fixed),len(query)))
        pivot = select([e for x,y,e in query],len(query)//2)
        low = [(x,y) for x,y,e in query if not pivot < e]
        if len(topo(n,fixed+low)) < n:
            upper = pivot
            query = [a for a in query if a[2] < pivot]
        else:
            fixed.extend(low)
            query = [a for a in query if pivot < a[2]]
    return True,upper
