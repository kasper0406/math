"""Partition selection and comparison of internal directions. Undirected symmetric arcs."""
from support import tree_caps, components
from iris_zone import zones


def nearest(n,E,ids):
    best = [None]*n
    for x,y,w in E:
        if ids[x]==ids[y]:
            continue
        key = w,x,y
        for i in (ids[x],ids[y]):
            if best[i] is None or key<best[i]:
                best[i] = key
    return best


def select(n,A,s,method):
    assert method in ("plain","guard")
    E = [(x,y,w) for x,y,w in A if x<y]
    tree = [[] for _ in range(n)]
    best = nearest(n,E,list(range(n)))
    def join(candidates):
        # Deduplicate opposite choices and take a spanning forest on ties.
        adj = [[] for _ in range(n)]
        for x,y,w in candidates:
            adj[x].append((y,w))
            adj[y].append((x,w))
        seen = [False]*n
        links = []
        for u in range(n):
            if seen[u]:
                continue
            seen[u] = True
            q = [u]
            for x in q:
                for y,w in adj[x]:
                    if not seen[y]:
                        seen[y] = True
                        q.append(y)
                        links.append((x,y,w))
        return links
    if method=="plain":
        links = join((wxy[1],wxy[2],wxy[0]) for wxy in best if wxy is not None)
    else:
        links = join((x,y,w) for x,y,w in E if w==best[x][0] and w==best[y][0])
    def labels(B):
        return components(n,B+[(y,x,w) for x,y,w in B])
    ids = labels(links)
    D = [0]*n
    for x,y,w in links:
        D[ids[x]] += w
    best = nearest(n,E,ids)
    for i,b in enumerate(best):
        if b is None:
            continue
        w,x,y = b
        if method=="plain" or (i!=ids[s] and D[i]+D[i]<w):
            # In a common strict edge order every cycle of choices
            # consists of the same edge chosen in both directions.
            if i==ids[y] and best[ids[x]]==b:
                j = ids[x]
                if method=="plain" or (j!=ids[s] and D[j]+D[j]<w):
                    continue
            links.append((x,y,w))
    ids = labels(links)
    for x,y,w in links:
        tree[x].append((y,w))
        tree[y].append((x,w))
    return ids,tree


def relax(cost,y,t):
    if cost[y] is None or t<cost[y]:
        cost[y] = t


def filter_arcs(n,A,s,ids,tree,mode="base",stats=None):
    """Given a partition and its spanning forest, drop slack internal arcs only.
    All cost operations use addition or comparisons. A contains both directions.
    """
    assert mode in ("base","shared","pred","layers","zone","pool","joint","witness","avoid")
    rows = [[] for _ in range(n)]
    boundary = [[] for _ in range(n)]
    direct,lower = [None]*n,[None]*n
    owner = [None]*n
    for x,y,w in A:
        rows[x].append((y,w))
        if ids[x]==ids[y]:
            relax(lower,y,w)
        else:
            relax(direct,y,w)
            boundary[ids[y]].append((x,y,w))
            if owner[x] is None or w<owner[x][0]:
                owner[x] = w,ids[y]
    U,ceil = [None]*n,[None]*n
    U[s] = 0
    q = [s]
    for x in q:
        relax(ceil,ids[x],U[x])
        for y,w in rows[x]:
            if U[y] is None:
                U[y] = U[x]+w
                q.append(y)
    assert len(q)==n
    entry = [x==s or w is not None for x,w in enumerate(direct)]
    eligible = [False]*n
    eligible[s] = True
    kids = [[] for _ in range(n)]
    active,down,up = [False]*n,[None]*n,[None]*n
    subtree,far = [0]*n,[0]*n
    seen = [False]*n
    count,price,head = [0]*n,[None]*n,[None]*n
    cap,shift = [None]*n,[None]*n
    scans = excluded = 0
    for x in range(n):
        if seen[x] or not entry[x]:
            continue
        seen[x] = True
        i = ids[x]
        q = [x]
        for u in q:
            for v,w in tree[u]:
                if not seen[v]:
                    seen[v] = True
                    q.append(v)
                    kids[u].append((v,w))
        if mode=="base":
            for y in q:
                if direct[y] is not None and direct[y]<=ceil[i]:
                    eligible[y] = True
        elif i!=ids[s]:
            tails = []
            for t,y,w in boundary[i]:
                if not count[t]:
                    tails.append(t)
                count[t] += 1
                if price[t] is None or w<price[t]:
                    price[t],head[t] = w,y
            candidates = []
            for t in tails:
                if ceil[i]<price[t]:
                    continue
                if mode!="shared" and t!=s and owner[t][1]==i:
                    # For a fewest-hop minimizer any last exterior predecessor
                    # must lack a no-costlier direct replacement into this part.
                    scans += len(rows[t])
                    if all(ids[p]==i or (price[p] is not None and
                            price[p]<=w+price[t]) for p,w in rows[t]):
                        excluded += 1
                        continue
                candidates.append(t)
            assert candidates
            heavy = max(candidates,key=count.__getitem__)
            for t in candidates:
                if t!=heavy:
                    eligible[head[t]] = True
            shift[i] = price[heavy]
            for t,y,w in boundary[i]:
                if t==heavy:
                    relax(cap,y,w)
            for u in reversed(q):
                for v,w in kids[u]:
                    if cap[v] is not None:
                        relax(cap,u,cap[v]+w)
            for u in q:
                for v,w in kids[u]:
                    relax(cap,v,cap[u]+w)
            for t in tails:
                count[t],price[t] = 0,None
        if any(eligible[u] for u in q):
            tree_caps(q,kids,entry,eligible,subtree,far,active,down,up)
        else:
            assert shift[i] is not None
    assert all(seen) and scans<=len(A)
    if stats is not None:
        stats.update(scans=scans,excluded=excluded)
    extra = mode not in ("base","shared","pred")
    if extra:
        gaps,dist,avoid = zones(rows,ids,tree,entry,s,mode,stats)
    keep = []
    for x,y,w in A:
        if ids[x]==ids[y]:
            test = (0 if entry[x] else lower[x])+w
            if far[y]<test and (cap[y] is None or cap[y]<test+shift[ids[y]]):
                continue
            if mode=="avoid" and avoid[0][y] and 0<w:
                pair = avoid[1][x]
                if pair is not None and pair[1]<pair[0]+w:
                    continue
            if extra and gaps[ids[y]] is not None:
                upper,offset = gaps[ids[y]]
                if upper+dist[y]<offset+test:
                    continue
        keep.append((x,y,w))
    return keep


def expose(n,A,tree):
    """Second partition. Peel tree leaves with high input degree simultaneously."""
    degree = [0]*n
    for x,y,w in A:
        degree[x] += 1
    peel = [len(tree[x])==1 and degree[x]>=4 for x in range(n)]
    forest = [[(y,w) for y,w in row if not peel[x] and not peel[y]]
              for x,row in enumerate(tree)]
    ids = components(n,[(x,y,w) for x,row in enumerate(forest) for y,w in row])
    return ids,forest
