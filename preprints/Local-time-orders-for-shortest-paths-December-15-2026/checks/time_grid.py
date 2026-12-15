"""Evaluate strictly increasing sequences of proposed vertex times."""
from time_arcs import Event, zero_order


def grid(g,pred,steps,b,audit=False):
    """Return a row dependency order. A state can also keep its last price."""
    n = len(g)
    rank = zero_order(g)
    rows,wait,arcs = [],[],[]
    for x,s in enumerate(steps):
        assert s >= 0
        times = []
        neg = 0
        if s > 0:
            for _ in range(b):
                neg = neg+s
                times.append(Event(x,x,0,pred[x],neg,(rank[x],)))
            times.reverse()
        pos = pred[x]
        for _ in range((b if s>0 else 0)+1):
            times.append(Event(x,x,0,pos,0,(rank[x],)))
            pos = pos+s
        rows.append(times)
        for t in times:
            t.v = len(arcs)
            wait.append(t)
            arcs.append([])

    def depend(z,t,w):
        t.degree += 1
        z.after.append(t)
        arcs[t.v].append((z.v,w))

    for x,row in enumerate(g):
        for i in range(1,len(rows[x])):
            depend(rows[x][i-1],rows[x][i],0)
        for y,w in row:
            # At every y time take the last x state strictly earlier in
            # time, breaking ties by the topological rank on zero arcs.
            i = 0
            for t in rows[y]:
                while i < len(rows[x]) and rows[x][i] < t:
                    i += 1
                if i:
                    depend(rows[x][i-1],t,w)
                else:
                    arcs[t.v].append((-1-x,w))
    q = [t for t in wait if not t.degree]
    for t in q:
        for u in t.after:
            u.degree -= 1
            if u.degree == 0:
                q.append(u)
        t.after.clear()
    assert len(q) == len(wait)
    if audit:
        assert len({t.v for t in q}) == len(q)
    return q,arcs


def scan(plan,a):
    order,arcs = plan
    state = [None]*len(arcs)
    out = list(a)
    for t in order:
        best = a[t.u]
        for i,w in arcs[t.v]:
            d = state[i] if i >= 0 else a[-1-i]
            if d+w < best:
                best = d+w
        state[t.v] = out[t.u] = best
    return out


def incoming(g):
    steps = [None]*len(g)
    for row in g:
        for y,w in row:
            if 0 < w and (steps[y] is None or w < steps[y]):
                steps[y] = w
    return [s if s is not None else 0 for s in steps]

def solve(n,edges,seeds,pred=None,*,steps=None,width=None,audit=False):
    """Use one scale per vertex. A nonnegative supplied scale is optional."""
    from merge_repair import prepare,relax,repair
    from time_arcs import Work
    g,a,ids = prepare(n,edges,seeds,None)
    p = list(a)
    s = incoming(g)
    for x,v in enumerate(ids):
        if v is not None:
            if pred is not None and pred[x] is not None:
                p[v] = pred[x]
            if steps is not None and steps[x] is not None:
                s[v] = steps[x]
    k = len(g)
    volume = k+sum(map(len,g))
    budget = 8*(volume+k*k.bit_length())
    work = Work()
    plan = None
    b = 0 if width is None else width
    while k:
        cost = (b+1)*volume
        if plan is None:
            if budget < cost:
                break
            plan = grid(g,p,s,b,audit)
            work.stages.append([b,len(plan[0]),0])
            budget -= cost
        if budget < cost:
            break
        budget -= cost
        work.stages[-1][2] += 1
        f = scan(plan,a)
        a = relax(g,f)
        if a == f:
            return [None if v is None else a[v] for v in ids],work
        if width is None:
            plan = None
            b = 2*b+1
    a,work.pops = repair(g,a)
    return [None if v is None else a[v] for v in ids],work
