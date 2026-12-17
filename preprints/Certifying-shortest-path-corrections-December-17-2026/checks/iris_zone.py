"""Budgeted per-part search and comparison-addition repair of exterior potentials.
Rows must give both directions. Part labels are in [0,n).
"""


def ownership(rows,ids,tree,groups,roots,s):
    """Keep parts with a branching entry. Other vertices may serve as exterior."""
    owner = [-1]*len(rows)
    owner[s] = -2
    order = []
    for i,r in enumerate(roots):
        if r is not None and len(tree[r])>=4:
            for x in groups[i]:
                owner[x] = i
                order.append(x)
    for i,r in enumerate(roots):
        if r is not None and owner[r]==i:
            for x,_ in rows[r]:
                if owner[x]==-1:
                    owner[x] = -2
    for x in order:
        for y,_ in rows[x]:
            if owner[y]==-1:
                owner[y] = owner[x]
                order.append(y)
    return owner


def zones(rows,ids,tree,entry,s,mode,stats,budget_factor=2):
    n = len(rows)
    groups = [[] for _ in rows]
    for x,i in enumerate(ids):
        groups[i].append(x)
    roots = [None]*n
    for i,part in enumerate(groups):
        if part and i!=ids[s]:
            roots[i] = max((x for x in part if entry[x]),key=lambda x:len(tree[x]))
    pooled = mode in ("pool","joint","witness","avoid")
    if pooled:
        owner = ownership(rows,ids,tree,groups,roots,s)
    # The arrays below are shared across parts. Only the touched rows are reset.
    level = [-1]*n
    frozen = [False]*n
    tree_dist,route = [None]*n,[None]*n
    menu,choice = [None]*n,[0]*n
    hi,lo = [None]*n,[None]*n
    gaps = [None]*n
    visited = scanned = lowered = floor = 0
    for i,part in enumerate(groups):
        if not part or i==ids[s]:
            continue
        r = roots[i]
        if pooled and len(tree[r])<4:
            continue
        tree_dist[r] = 0
        order = [r]
        for x in order:
            for y,w in tree[x]:
                if tree_dist[y] is None:
                    tree_dist[y] = tree_dist[x]+w
                    order.append(y)
            level[x],route[x],menu[x] = 0,tree_dist[x],(0,0,0)
        assert len(order)==len(part)
        for u,w in rows[r]:
            frozen[u] = True
        # A vertex declined for lack of budget cannot become affordable later.
        budget = budget_factor*sum(len(rows[u]) for u in part)
        for x in order:
            for y,w in rows[x]:
                if level[y]>=0 or frozen[y] or y==s:
                    continue
                if (owner[y]==i if pooled else len(rows[y])<=budget):
                    if not pooled:
                        budget -= len(rows[y])
                    scanned += len(rows[y])
                    level[y] = level[x]+1
                    order.append(y)
        zone = order[len(part):]
        visited += len(zone)
        cost = [0]+[None]*(level[order[-1]])
        for x in zone:
            k = level[x]
            a = b = None
            for y,w in rows[x]:
                if level[y]!=k-1:
                    continue
                if cost[k] is None or w<cost[k]:
                    cost[k] = w
                t = w+menu[y][0]
                u = w+route[y]
                if a is None or t<a:
                    a = t
                if b is None or u<b:
                    b = u
            menu[x] = [a,a,None]
            route[x] = b
        for k in range(1,len(cost)):
            cost[k] += cost[k-1]
        for x in zone:
            # One exception to strictly decreasing layer number.
            k = level[x]
            for y,w in rows[x]:
                if level[y]<0:
                    continue
                t = w+menu[y][int(level[y]<k)]
                if t<menu[x][1]:
                    menu[x][1] = t
            menu[x][2] = cost[k]
            assert menu[x][2]<=menu[x][1]<=menu[x][0]
            choice[x] = 2 if mode=="layers" else 0
        # Every vertex visits this queue at most three times.
        queue = order[:]
        for x in queue:
            h = menu[x][choice[x]]
            for y,w in rows[x]:
                if level[y]<1:
                    continue
                if h+w<menu[y][choice[y]]:
                    while h+w<menu[y][choice[y]]:
                        choice[y] += 1
                        assert choice[y]<=2
                    queue.append(y)
        lowered += sum(choice[x]==1 for x in zone)
        floor += sum(choice[x]==2 for x in zone)
        gates = []
        for x in order:
            hx = menu[x][choice[x]]
            for p,w in rows[x]:
                if level[p]>=0:
                    assert menu[p][choice[p]]<=hx+w
                    continue
                if lo[p] is None:
                    gates.append(p)
                if lo[p] is None or w+hx<lo[p]:
                    lo[p] = w+hx
                if hi[p] is None or w+route[x]<hi[p]:
                    hi[p] = w+route[x]
        assert gates
        # Maximize hi[p]-lo[p] by cross-addition only.
        a = gates[0]
        for p in gates:
            if hi[a]+lo[p]<hi[p]+lo[a]:
                a = p
        gaps[i] = hi[a],lo[a]
        for p in gates:
            hi[p] = lo[p] = None
        for u,w in rows[r]:
            frozen[u] = False
        for x in order:
            level[x],choice[x] = -1,0
    assert scanned<=(1 if pooled else budget_factor)*sum(map(len,rows))
    if stats is not None:
        stats.update(visited=visited,scanned=scanned,one_exception=lowered,floor=floor)
    if mode in ("joint","witness","avoid"):
        joint_bounds(rows,ids,tree,roots,owner,gaps,stats,mode!="joint")
    avoid = anchor_bounds(rows,ids,groups,roots,tree,owner,tree_dist,stats) if mode=="avoid" else None
    return gaps,tree_dist,avoid


def less(u,v):
    """Compare signed lengths represented as differences without subtraction."""
    return u[0]+v[1]<v[0]+u[1]


def exterior_forest(rows,owner):
    """One global forest outside all target pieces, rooted at incident gates."""
    root = list(range(len(rows)))
    dist = [None]*len(rows)
    for r in range(len(rows)):
        if owner[r]!=-2 or dist[r] is not None or not any(owner[y]>=0 for y,_ in rows[r]):
            continue
        dist[r] = 0
        order = [r]
        for x in order:
            for y,w in rows[x]:
                if owner[y]<0 and dist[y] is None:
                    root[y] = r
                    dist[y] = dist[x]+w
                    order.append(y)
    return root,dist


def joint_bounds(rows,ids,tree,roots,owner,gaps,stats,witness):
    """Try a single potential for all targets in a connected gate-free piece.
    The minimum exterior price at an anchor supplies a proposed part offset.
    The potential is used only after checking every internal inequality.
    """
    n = len(rows)
    target = [r is not None and len(tree[r])>=4 for r in roots]
    anchor_price = [0]*n
    for i,r in enumerate(roots):
        if target[i]:
            anchor_price[i] = min((w for p,w in rows[r] if owner[p]==-2),default=0)
    seen = [False]*n
    h,lower,direct = [None]*n,[None]*n,[None]*n
    cluster,best = [None]*n,[None]*n
    if witness:
        root,dist = exterior_forest(rows,owner)
    level = [-1]*n
    used = rejected = incomplete = coupled = 0
    for z in range(n):
        if owner[z]<0 or seen[z]:
            continue
        piece = [z]
        seen[z] = True
        bfs = []
        anchors = []
        for x in piece:
            if target[ids[x]]:
                if roots[ids[x]]==x:
                    anchors.append(x)
                h[x] = 0,anchor_price[ids[x]]
                level[x] = 0
                bfs.append(x)
            for y,_ in rows[x]:
                if owner[y]>=0 and not seen[y]:
                    seen[y] = True
                    piece.append(y)
        for x in bfs:
            a,b = h[x]
            for y,w in rows[x]:
                if owner[y]<0:
                    continue
                if level[y]<0:
                    level[y] = level[x]+1
                    bfs.append(y)
                if level[y]==level[x]+1:
                    t = a+w,b
                    if h[y] is None or less(t,h[y]):
                        h[y] = t
        assert len(bfs)==len(piece)
        gates = []
        valid = True
        for x in piece:
            a,b = h[x]
            for y,w in rows[x]:
                t = a+w,b
                if owner[y]>=0:
                    if less(t,h[y]):
                        valid = False
                else:
                    if lower[y] is None:
                        gates.append(y)
                    if lower[y] is None or less(t,lower[y]):
                        lower[y] = t
        assert gates
        if not valid:
            rejected += 1
        else:
            clusters = []
            if witness:
                for p in gates:
                    k = root[p]
                    a,b = lower[p]
                    t = a,b+dist[p]
                    if cluster[k] is None:
                        clusters.append(k)
                    if cluster[k] is None or less(t,cluster[k]):
                        cluster[k] = t
            for r in anchors:
                i = ids[r]
                contacts = []
                for p,w in rows[r]:
                    if owner[p]<0:
                        if direct[p] is None:
                            contacts.append(p)
                        if direct[p] is None or w<direct[p]:
                            direct[p] = w
                if len(contacts)==len(gates):
                    worst = None
                    for p in contacts:
                        a,b = lower[p]
                        t = direct[p]+b,anchor_price[i]+a
                        if worst is None or less(worst,t):
                            worst = t
                    if less(worst,gaps[i]):
                        gaps[i] = worst
                        used += 1
                else:
                    incomplete += 1
                if witness:
                    touched = []
                    for p in contacts:
                        k = root[p]
                        t = direct[p]+dist[p]
                        if best[k] is None:
                            touched.append(k)
                        if best[k] is None or t<best[k]:
                            best[k] = t
                    if len(touched)==len(clusters):
                        worst = None
                        for k in touched:
                            a,b = cluster[k]
                            t = best[k]+b,anchor_price[i]+a
                            if worst is None or less(worst,t):
                                worst = t
                        if less(worst,gaps[i]):
                            gaps[i] = worst
                            coupled += 1
                    for k in touched:
                        best[k] = None
                for p in contacts:
                    direct[p] = None
            for k in clusters:
                cluster[k] = None
        for p in gates:
            lower[p] = None
    if stats is not None:
        stats.update(improved=used,rejected=rejected,incomplete=incomplete,coupled=coupled)


def anchor_bounds(rows,ids,groups,roots,tree,owner,tree_dist,stats):
    """For an incoming edge to r, condition on reaching its tail without r.
    Potentials on the interior may use any true upper walks from outside to r.
    """
    n = len(rows)
    exterior = [[] for _ in rows]
    for x,i in enumerate(owner):
        if i>=0 and ids[x]!=i:
            exterior[i].append(x)
    cost,offer = [None]*n,[None]*n
    layer = [-1]*n
    h = [None]*n
    ready = [False]*n
    verified = failed = 0
    for i,r in enumerate(roots):
        if r is None or len(tree[r])<4:
            continue
        part = groups[i]
        # Never scan the row of a frozen gate on behalf of this part.
        for p,w in rows[r]:
            if ids[p]!=i and (cost[p] is None or w<cost[p]):
                cost[p] = w
        front = []
        for x in exterior[i]:
            for p,w in rows[x]:
                if layer[p]<0 and cost[p] is not None:
                    if cost[x] is None:
                        front.append(x)
                        layer[x] = 0
                    if cost[x] is None or w+cost[p]<cost[x]:
                        cost[x] = w+cost[p]
        for x in front:
            for y,w in rows[x]:
                if owner[y]!=i or ids[y]==i:
                    continue
                if layer[y]<0:
                    layer[y] = layer[x]+1
                    front.append(y)
                if layer[y]==layer[x]+1 and (cost[y] is None or cost[x]+w<cost[y]):
                    cost[y] = cost[x]+w
        # A local tree walk also supplies an offer at every exterior contact.
        contacts = []
        for x in part:
            for p,w in rows[x]:
                if ids[p]==i:
                    continue
                if offer[p] is None:
                    contacts.append(p)
                    offer[p] = cost[p]
                if offer[p] is None or w+tree_dist[x]<offer[p]:
                    offer[p] = w+tree_dist[x]
        inside = []
        for x in part:
            if x==r:
                continue
            for p,w in rows[x]:
                if ids[p]!=i:
                    t = w,offer[p]
                    if h[x] is None or less(t,h[x]):
                        h[x] = t
            if h[x] is not None:
                layer[x] = 0
                inside.append(x)
        for x in inside:
            a,b = h[x]
            for y,w in rows[x]:
                if ids[y]!=i or y==r:
                    continue
                if layer[y]<0:
                    layer[y] = layer[x]+1
                    inside.append(y)
                if layer[y]==layer[x]+1:
                    t = a+w,b
                    if h[y] is None or less(t,h[y]):
                        h[y] = t
        valid = all(not less((h[x][0]+w,h[x][1]),h[y])
                    for x in inside for y,w in rows[x] if ids[y]==i and y!=r)
        if valid:
            ready[r] = True
            verified += 1
        else:
            failed += 1
        for p in contacts:
            offer[p] = cost[p] = None
        for x in exterior[i]:
            cost[x] = None
            layer[x] = -1
        for x in inside:
            layer[x] = -1
    if stats is not None:
        stats.update(verified=verified,failed=failed)
    return ready,h
