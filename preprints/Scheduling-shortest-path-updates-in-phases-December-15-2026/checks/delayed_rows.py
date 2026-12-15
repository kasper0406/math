"""Exact paths by spacing repeated row scans. Costs are opaque.
Integers in the calendar come from the graph and ordinal predictions.
"""
from dataclasses import dataclass, field
from clock_queues import FibHeap


@dataclass
class Work:
    volume: int = 0
    due: int = 0
    improvements: int = 0
    combined: int = 0
    fallback: bool = False
    pops: int = 0
    visits: list = field(default_factory=list)
    first: list = field(default_factory=list)
    last: list = field(default_factory=list)


def plan(g,base,spacing):
    # Rank by the longest path of increasing estimated costs. Vertex
    # indices break ties. A missing estimate is above all real costs.
    n = len(g)
    def before(x,y):
        if base[x] == base[y]:
            return x < y
        return base[y] is None or (base[x] is not None and base[x] < base[y])
    indeg = [0]*n
    for x,row in enumerate(g):
        for y,w in row:
            if before(x,y):
                indeg[y] += 1
    line = [x for x in range(n) if indeg[x] == 0]
    h = [0]*n
    for x in line:
        for y,w in g[x]:
            if before(x,y):
                h[y] = max(h[y],h[x]+spacing[y])
                indeg[y] -= 1
                if indeg[y] == 0:
                    line.append(y)
    assert len(line) == n
    return h


def tree(g,seeds):
    a = list(seeds)
    line = [x for x,c in enumerate(a) if c is not None]
    for x in line:
        for y,w in g[x]:
            if a[y] is None:
                a[y] = a[x]+w
                line.append(y)
    return a


def repair(g,labels,st):
    st.fallback = True
    q = FibHeap(len(g))
    for x,c in enumerate(labels):
        if c is not None:
            q.offer(x,c)
    while q:
        t,x = q.pop()
        st.pops += 1
        for y,w in g[x]:
            if labels[y] is None or t+w < labels[y]:
                labels[y] = t+w
                q.offer(y,t+w)


def solve(n,edges,seeds,*,forecast=None,height=None,period=None,warm=True,
          cap=True,audit=False,history=None):
    """period[x] is a positive integer, a minimum gap in ticks between
    successive scans of x. height[x] is its earliest possible scan.
    Forecast affects ordering only. An optional warm start first sends
    the tree prices simultaneously and triggers only strict improvements.
    """
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w < 0:
            raise ValueError("nonnegative lengths required")
        g[x].append((y,w))
    mass = [1+len(row) for row in g]
    volume = sum(mass)
    b = mass if period is None else list(period)
    if len(b)!=n or any(type(v)!=int or v < 1 for v in b):
        raise ValueError("positive integer periods required")
    base = tree(g,seeds)
    if height is None:
        height = plan(g,base if forecast is None else forecast,b)
    if len(height)!=n or any(type(v)!=int or v<0 for v in height):
        raise ValueError("nonnegative integer heights required")
    horizon = max(height,default=0)+sum(b)
    if horizon > 8*volume:
        raise ValueError("use a linear integer horizon")
    slots = [[] for _ in range(horizon+1)]
    st = Work(visits=[0]*n,first=[None]*n,last=[None]*n)
    at = [None]*n
    d = list(base) if warm else [None]*n
    if audit:
        from graph_tools import oracle
        ref = oracle(n,edges,seeds)
        correct = [-1 if c == ref[x] and warm else None for x,c in enumerate(d)]
        sent = [None]*n

    def offer(x,z,t):
        if d[x] is not None and not z < d[x]:
            return
        d[x] = z
        st.improvements += 1
        if at[x] is not None:
            st.combined += 1
            return
        u = max(t+1,height[x])
        if st.last[x] is not None:
            u = max(u,st.last[x]+b[x])
        # Every reachable vertex has an exact broadcast by the horizon.
        # An offer made at its start must therefore already be redundant
        # if the computed appointment would exceed the calendar.
        assert u <= horizon, (x,u,horizon)
        at[x] = u
        slots[u].append(x)

    if warm:
        for x,c in enumerate(base):
            if c is not None:
                for y,w in g[x]:
                    offer(y,c+w,-1)
    else:
        for x,c in enumerate(seeds):
            if c is not None:
                offer(x,c,-1)
    budget = 3*volume+n*max(1,n.bit_length())
    for t,batch in enumerate(slots):
        send = []
        for x in batch:
            assert at[x] == t and (st.last[x] is None or st.last[x]+b[x] <= t)
            if cap and st.volume+mass[x] > budget:
                repair(g,d,st)
                if audit:
                    assert d == ref
                return d,st
            at[x] = None
            st.visits[x] += 1
            st.due = t
            if st.first[x] is None:
                st.first[x] = t
            st.last[x] = t
            st.volume += mass[x]
            if audit:
                assert sent[x] is None or d[x] < sent[x]
                sent[x] = d[x]
                if d[x] == ref[x]:
                    assert correct[x] is None
                    correct[x] = t
            send.append((x,d[x]))
            if history is not None:
                history.append((t,x,d[x]))
        for x,c in send:
            for y,w in g[x]:
                offer(y,c+w,t)
    if audit:
        assert d == ref
        audit_run(g,seeds,base if warm else seeds,ref,correct,height,b,mass,st,warm)
    return d,st

def audit_run(g,seeds,base,d,correct,h,b,mass,st,warm):
    # The auxiliary optimization is for independent verification only.
    from heapq import heappop, heappush
    n = len(g)
    early = [None]*n
    q = []
    for x,z in enumerate(d):
        if z is not None and base[x] == z:
            early[x] = -1 if warm else h[x]
            heappush(q,(early[x],x))
    while q:
        t,x = heappop(q)
        if early[x] != t:
            continue
        for y,w in g[x]:
            if d[x]+w != d[y]:
                continue
            s = max(h[y], t+b[y]) if t >= 0 else h[y]
            if early[y] is None or s < early[y]:
                early[y] = s
                heappush(q,(s,y))
    charge = 0
    for v,z in enumerate(d):
        if z is None or early[v] == -1:
            assert not st.visits[v]
            continue
        assert correct[v] == st.last[v] <= early[v]
        assert early[v] <= max(h)+sum(b)
        assert st.first[v] >= h[v]
        assert st.visits[v] <= 1+(early[v]-h[v])//b[v]
        charge += mass[v]*(1+(early[v]-h[v])//b[v])
    assert st.volume <= charge
