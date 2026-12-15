"""One region. Reopen only the local subgraph reachable from live entries."""
from walk_align import solve as band


def dag(n,arcs,seeds):
    adj = [[] for _ in range(n)]
    degree = [0]*n
    for x,y,w in arcs:
        adj[x].append((y,w))
        degree[y] += 1
    line = [x for x in range(n) if not degree[x]]
    out = list(seeds)
    for x in line:
        for y,w in adj[x]:
            degree[y] -= 1
            if not degree[y]:
                line.append(y)
            if out[x] is not None and (out[y] is None or out[x]+w < out[y]):
                out[y] = out[x]+w
    if len(line) != n:
        raise ValueError("use the DAG solver only on acyclic local arcs")
    return out


def reachable(n,inside,outside,seeds,local=band,audit=False):
    if any(w < 0 for _,_,w in inside+outside):
        raise ValueError("nonnegative costs required")
    g = [[] for _ in range(n)]
    ext = [[] for _ in range(n)]
    toll = [None]*n
    for x,y,w in inside:
        g[x].append((y,w))
    for x,y,w in outside:
        ext[x].append((y,w))
        if toll[x] is None or w < toll[x]:
            toll[x] = w
    d = list(seeds)
    live = [x for x,c in enumerate(d) if c is not None]
    fixed = [False]*n
    idx = [-1]*n
    history = []
    count = [0]*n
    volume = 0
    if audit:
        from graph_tools import oracle
        ref = oracle(n,inside+outside,seeds)
    while live:
        for i,x in enumerate(live):
            idx[x] = i
        arcs = []
        for x in live:
            count[x] += 1
            volume += 1+len(g[x])
            for y,w in g[x]:
                if fixed[y]:
                    continue
                if idx[y] < 0:
                    idx[y] = len(live)
                    live.append(y)
                arcs.append((idx[x],idx[y],w))
        values = local(len(live),arcs,[d[x] for x in live])
        for x,z in zip(live,values):
            assert z is not None
            d[x] = z
            idx[x] = -1
        t = min((d[x]+toll[x] for x in live if toll[x] is not None),default=None)
        if audit:
            assert t == min((ref[x]+toll[x] for x in range(n) if ref[x] is not None
                            and toll[x] is not None and not fixed[x]),default=None)
        if t is not None:
            history.append(t)
        closed = []
        pending = []
        for x in live:
            if t is None or d[x] <= t:
                fixed[x] = True
                closed.append(x)
            else:
                pending.append(x)
        assert closed
        for x in closed:
            for y,w in ext[x]:
                if not fixed[y] and (d[y] is None or d[x]+w < d[y]):
                    if d[y] is None:
                        pending.append(y)
                    d[y] = d[x]+w
        live = pending
    if audit:
        assert d == ref
        # Independently check the per-vertex interval bound. The audit
        # takes extra time and does not participate in the algorithm.
        incoming = [[] for _ in range(n)]
        for x,y,w in outside:
            if ref[x] is not None:
                incoming[y].append(ref[x])
        rev = [[] for _ in range(n)]
        for x,y,w in inside:
            rev[y].append(x)
        for v in range(n):
            if ref[v] is None:
                assert count[v] == 0
                continue
            seen = {v}
            ancestors = [v]
            for x in ancestors:
                for y in rev[x]:
                    if y not in seen:
                        seen.add(y)
                        ancestors.append(y)
            from_seed = any(seeds[x] is not None for x in seen)
            a = None if from_seed else min(l for y in seen for l in incoming[y])
            assert count[v] <= 1+sum((a is None or a <= t) and t <= ref[v] for t in history)
    return d,history,count,volume
