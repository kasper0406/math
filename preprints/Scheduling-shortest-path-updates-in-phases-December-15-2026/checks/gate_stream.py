"""Indexed shortest paths via charges on late arrivals.

Within a phase only arrivals that clear a price test propagate. Other
offers compete for the start of the next phase. At the first tick of each phase a DAG on
the current batch lets a price travel through many improving vertices.
The audit counters measure row scans, excluding preprocessing.
"""
from dataclasses import dataclass, field
from delayed_rows import tree, repair


def margin(x,y,w,arrival,upper):
    return arrival+w <= upper[y]


@dataclass
class Work:
    volume: int = 0
    phases: list = field(default_factory=list)
    visits: list = field(default_factory=list)
    fallback: bool = False
    pops: int = 0
    shortcuts: int = 0


def solve(n,edges,seeds,*,fast=margin,jump=True,cap=True,history=None,trace=None):
    if n < 1 or len(seeds) != n:
        raise ValueError("check vertex and seed counts")
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w<0:
            raise ValueError("negative length")
        g[x].append((y,w))
    a = tree(g,seeds)
    sent = a.copy()
    work = Work(visits=[0]*n)
    budget = 3*(n+len(edges))+n*n.bit_length()
    tick = [None]*n
    later = [None]*n
    batch = []
    waiting = []

    def queue(row,values,y,z):
        if z < sent[y]:
            if values[y] is None:
                values[y] = z
                row.append(y)
            elif z < values[y]:
                values[y] = z

    def send(x,c,targets):
        for y,w in g[x]:
            z = c+w
            if z < sent[y]:
                if fast(x,y,w,z,a):
                    queue(targets,tick,y,z)
                else:
                    queue(waiting,later,y,z)

    for x,c in enumerate(a):
        if c is not None:
            send(x,c,batch)

    active = [None]*n
    frozen = [None]*n
    indeg = [0]*n

    def forward(x,y):
        return frozen[y] is not None and (frozen[x],x)<(frozen[y],y)

    while batch or waiting:
        j = len(work.phases)
        before = work.volume
        depth = 0
        while batch:
            for x in batch:
                if cap and work.volume+1+len(g[x]) > budget:
                    repair(g,sent,work)
                    return sent,work
                work.volume += 1+len(g[x])
                work.visits[x] += 1
                active[x] = frozen[x] = tick[x]
                assert active[x] < sent[x] and indeg[x]==0
                tick[x] = None
            if jump and depth == 0 and len(batch)>1:
                for x in batch:
                    for y,w in g[x]:
                        if forward(x,y):
                            indeg[y] += 1
                q = [x for x in batch if not indeg[x]]
                for x in q:
                    for y,w in g[x]:
                        if forward(x,y):
                            z = active[x]+w
                            if z < active[y] and fast(x,y,w,z,a):
                                active[y] = z
                                work.shortcuts += 1
                            indeg[y] -= 1
                            if not indeg[y]:
                                q.append(y)
                assert len(q)==len(batch)
            for x in batch:
                sent[x] = active[x]
                frozen[x] = None
                if trace is not None:
                    trace.append((j,depth,x,sent[x]))
            nxt = []
            for x in batch:
                send(x,sent[x],nxt)
                active[x] = None
            batch = nxt
            depth += 1
        work.phases.append((depth,work.volume-before))
        if history is not None:
            history.append(sent.copy())
        for y in waiting:
            queue(batch,tick,y,later[y])
            later[y] = None
        waiting.clear()
    if history is not None and not work.phases:
        history.append(sent.copy())
    return sent,work
