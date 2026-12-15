"""Exact shortest paths using suggested times at the two ends of each arc.

Real data use addition and comparison only. Vertex identifiers, arc identifiers
and event positions are ordinary integers. No real-to-integer operation.
"""
from dataclasses import dataclass, field
from heapq import merge

from merge_repair import prepare, relax, repair


@dataclass
class Work:
    stages: list = field(default_factory=list)
    pops: int = 0


class Event:
    __slots__ = ("u","v","w","pos","neg","key","after","degree")

    def __init__(self,x,y,w,pos,neg,key):
        self.u,self.v,self.w = x,y,w
        self.pos,self.neg,self.key = pos,neg,key
        self.after = []
        self.degree = 0

    def __lt__(self,other):
        p,q = self.pos+other.neg, other.pos+self.neg
        if p < q:
            return True
        if q < p:
            return False
        return self.key < other.key


def zero_order(g):
    degree = [0]*len(g)
    for row in g:
        for y,w in row:
            if not 0 < w:
                degree[y] += 1
    q = [x for x,v in enumerate(degree) if v == 0]
    rank = [None]*len(g)
    for t,x in enumerate(q):
        rank[x] = t
        for y,w in g[x]:
            if not 0 < w:
                degree[y] -= 1
                if degree[y] == 0:
                    q.append(y)
    assert len(q) == len(g)
    return rank


def schedule(g,pred,b,audit=False):
    """Produce any topological order of consecutive incident events."""
    assert b >= 0
    rank = zero_order(g)
    lists = [[] for _ in g]
    events = []
    for x,row in enumerate(g):
        for y,w in row:
            for a in (pred[x],pred[y]):
                stream = []
                if 0 < w:
                    total = 0
                    for _ in range(b):
                        total = total+w
                        stream.append(Event(x,y,w,a,total,(0,len(events)+len(stream))))
                    stream.reverse()
                    pos = a
                    for _ in range(b+2):
                        stream.append(Event(x,y,w,pos,0,(0,len(events)+len(stream))))
                        pos = pos+w
                else:
                    stream.append(Event(x,y,w,a,0,(rank[x]+1,len(events))))
                events.extend(stream)
                lists[x].append(stream)
                lists[y].append(stream)
    for streams in lists:
        prev = None
        for item in merge(*streams):
            if prev is not None:
                prev.after.append(item)
                item.degree += 1
            prev = item
    todo = [e for e in events if e.degree == 0]
    for e in todo:
        for nxt in e.after:
            nxt.degree -= 1
            if nxt.degree == 0:
                todo.append(nxt)
        e.after.clear()
    assert len(todo) == len(events)
    if audit:
        last = [None]*len(g)
        for e in todo:
            for v in (e.u,e.v):
                assert last[v] is None or last[v] < e
                last[v] = e
    return todo


def sweep(events,a):
    d = list(a)
    for e in events:
        pos = d[e.u]+e.w
        if pos < d[e.v]:
            d[e.v] = pos
    return d


def solve(n,edges,seeds,pred=None,*,width=None,audit=False):
    """If width is supplied repeat its order. Otherwise double the width.
    Guesses affect order only. Without guesses use first-discovery costs.
    """
    g,a,ids = prepare(n,edges,seeds,None)
    p = list(a)
    if pred is not None:
        for x,v in enumerate(ids):
            if v is not None and pred[x] is not None:
                p[v] = pred[x]
    k = len(g)
    m = sum(map(len,g))
    volume = k+m
    degree = list(map(len,g))
    for row in g:
        for y,w in row:
            degree[y] += 1
    charge = k+sum(v*max(1,v.bit_length()) for v in degree)
    budget = 8*(volume+k*k.bit_length())
    work = Work()
    events = None
    b = 0 if width is None else width
    while k:
        if events is None:
            cost = (b+1)*charge
            if budget < cost:
                break
            events = schedule(g,p,b,audit)
            work.stages.append([b,len(events),0])
            budget -= cost
        if budget < volume+len(events):
            break
        budget -= volume+len(events)
        work.stages[-1][2] += 1
        f = sweep(events,a)
        if audit:
            assert f == sweep(sorted(events),a)
        a = relax(g,f)
        if a == f:
            return [None if v is None else a[v] for v in ids],work
        if width is None:
            events = None
            b = 2*b+1
    a,work.pops = repair(g,a)
    return [None if v is None else a[v] for v in ids],work
