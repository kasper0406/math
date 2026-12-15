"""Construct a partial order by probing the graph of possible root claims."""


from graph_tools import components


def build(rows):
    # Rows of (destination, distance along tree plus edge cost, target price).
    # Largest price minus distance first, using cross addition on opaque data.
    def smaller(x,y):
        return x[2]+y[1] < y[2]+x[1]

    for row in rows:
        n = len(row)
        for i in range(n//2-1,-1,-1):
            t = row[i]
            while 2*i+1 < n:
                j = 2*i+1
                if j+1 < n and smaller(row[j],row[j+1]):
                    j += 1
                if not smaller(t,row[j]):
                    break
                row[i],i = row[j],j
            row[i] = t


def plan(rows,prices,starts,threshold,audit=False,blocked=None):
    """Return cheap order, expensive order and recorded probe sizes.

    Within each possible cycle, propagate feasible prices. Only origins
    whose probe finishes have to obey its order constraints.
    """
    n = len(rows)
    if not starts:
        return [],[],[],[False]*n
    floor = min(prices[r] for r in starts)
    # A barrier is never explored during the light pass, including when
    # another origin claims it. The price is recomputed before final cleanup.
    if blocked is None:
        incidence = [0]*n
        for x,row in enumerate(rows):
            for y,w,a in row:
                if floor+w < a:
                    incidence[x] += 1
                    incidence[y] += 1
        limit = max(3,len(starts).bit_length())
        blocked = [count >= limit for count in incidence]
    arcs = [(x,y,w) for x,row in enumerate(rows) if not blocked[x]
            for y,w,a in row if floor+w < a and not blocked[y]]
    cc = components(n,arcs)
    deg = [0]*n
    out = [[] for _ in rows]
    for x,y,w in arcs:
        if cc[x] != cc[y]:
            deg[cc[y]] += 1
            out[cc[x]].append(cc[y])
    topo = [x for x in range(n) if cc[x] == x and deg[x] == 0]
    for x in topo:
        for y in out[x]:
            deg[y] -= 1
            if deg[y] == 0:
                topo.append(y)
    buckets = [[] for _ in rows]
    for x in starts:
        if not blocked[x]:
            buckets[cc[x]].append(x)
    rows = [[(y,w,a) for y,w,a in row if cc[x] == cc[y]]
            if not blocked[x] and len(buckets[cc[x]]) >= 2 else []
            for x,row in enumerate(rows)]
    build(rows)
    seen = [-1]*n
    stamp = 0

    label = list(prices)
    def probe(r,bound):
        nonlocal stamp
        stamp += 1
        found = []
        q = [(r,prices[r])]
        seen[r], label[r] = stamp,prices[r]
        size = 0
        for x,t in q:
            if label[x] < t:
                continue
            row = rows[x]
            if not row:
                continue
            todo = [0]
            for i in todo:
                y,length,a = row[i]
                p = t+length
                if not p < a:
                    continue
                size += 1
                if size > bound:
                    return size,None
                if seen[y] != stamp:
                    seen[y],label[y] = stamp,p
                    found.append(y)
                    q.append((y,p))
                elif p < label[y]:
                    label[y] = p
                    q.append((y,p))
                if i*2+1 < len(row):
                    todo.append(i*2+1)
                if i*2+2 < len(row):
                    todo.append(i*2+2)
        return size,found

    # Edges to not-yet-classified vertices may be counted. Their incoming
    # counts are ignored if those vertices are deferred.
    indeg = [0]*n
    cheap = [False]*n
    heavy,sizes = [],[]
    for r in starts:
        if blocked[r]:
            sizes.append(0)
            continue
        size,found = probe(r,threshold)
        sizes.append(size)
        if found is None:
            heavy.append(r)
        else:
            cheap[r] = True
            for y in found:
                assert prices[r] < prices[y]
                indeg[y] += 1
    order = [r for r in starts if cheap[r] and not indeg[r]]
    for r in order:
        _,found = probe(r,threshold)
        for y in found:
            indeg[y] -= 1
            if cheap[y] and indeg[y] == 0:
                order.append(y)
    assert len(order)+len(heavy) == sum(not blocked[r] for r in starts)
    if audit:
        pos = {x:i for i,x in enumerate(order)}
        for r,size in zip(starts,sizes):
            if blocked[r]:
                continue
            if cheap[r]:
                best = {r:prices[r]}
                todo = [(prices[r],r)]
                from heapq import heappop, heappush
                while todo:
                    t,x = heappop(todo)
                    if best[x] < t:
                        continue
                    for y,w,a in rows[x]:
                        if t+w < best.get(y,a):
                            best[y] = t+w
                            heappush(todo,(t+w,y))
                total,reached = probe(r,threshold)
                assert total == size and set(reached) == set(best)-{r}
                assert all(label[y] == cost for y,cost in best.items())
                assert all(pos[r] < pos[y] for y in reached if cheap[y])
            else:
                assert size == threshold+1
    # The internal order was found locally. Concatenate components in
    # topological order so no later light launch can reach an earlier one.
    for x in topo:
        buckets[x].clear()
    for r in order:
        buckets[cc[r]].append(r)
    return [r for x in topo for r in buckets[x]],heavy,sizes,blocked
