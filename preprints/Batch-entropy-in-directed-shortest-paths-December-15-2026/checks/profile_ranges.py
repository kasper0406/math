"""Two-range specialization. General batching lives in profile_batches.py."""
from interval_seeds import lower_labels, Work
from profile_batches import solve
from window_reduction import by_components, two_via_one


def seeded(n, edges, seeds, *, audit=False, report=None):
    if n < 1 or len(seeds) != n or any(v is not None and v < 0 for v in seeds):
        raise ValueError("invalid graph or starts")
    a = min((w for _,_,w in edges),default=1)
    if a <= 0 or any(w > a+a for _,_,w in edges):
        raise ValueError("expected one positive range")

    def component(s, arcs, c):
        g = [[] for _ in range(s)]
        for x,y,w in arcs:
            g[x].append((y,w))
        steps = [min(z for z in c if z is not None)]
        for _ in range(2*s):
            steps.append(steps[-1]+a)
        cap = steps[-1]
        k = (2*s-1).bit_length()
        start = [z if z is not None and z < cap else None for z in c]
        low = lower_labels(g,start,steps,cap,a,k,Work())
        d,stats = solve(s,arcs,c,low,width=a,audit=audit)
        assert len(stats.groups) <= 5*k+1
        if audit:
            err = a
            for _ in range(5*k-1):
                err += a
            assert all(l <= z <= l+err for l,z in zip(low,d))
        if report is not None:
            report.append((s,len(arcs),stats.groups))
        return d
    return by_components(n,edges,seeds,component)


def single(n, edges, *, audit=False, report=None):
    if n < 1:
        raise ValueError("invalid graph")
    a = min((w for _,_,w in edges),default=1)
    b = min((w for _,_,w in edges if w > a+a),default=a)
    if a <= 0 or any(w > b+b for _,_,w in edges):
        raise ValueError("expected two positive ranges")
    def oracle(s,g,c):
        return seeded(s,g,c,audit=audit,report=report)
    return two_via_one(n,edges,oracle)[0]
