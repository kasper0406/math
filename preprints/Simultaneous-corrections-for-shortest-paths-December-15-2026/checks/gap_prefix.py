"""Indexed shortest paths by maximal batches of correct one-step offers.

The two input vectors are both starting costs. Using prior walk lengths as
base can reduce the heap to vertices with incorrect prior answers.
No inspection of real weight bits. Missing entries are None.
"""
from dataclasses import dataclass, field

from gap_select import select, take
from path_runs import prepare
from profile_batches import BatchHeap, Offset


@dataclass
class Work:
    groups: list = field(default_factory=list)
    trials: list = field(default_factory=list)
    inspected: int = 0
    relaxed: int = 0
    setup: int = 0
    offered: int = 0
    restored: int = 0
    partitions: int = 0
    heapified: int = 0
    pruned: int = 0
    announced: int = 0
    paid: int = 0
    touches: int = 0
    links: int = 0
    cuts: int = 0
    repair: object = None


def crossing(rows,key,g,limit):
    """First vertex through which prefix mass exceeds limit, or None."""
    while rows:
        pivot = select([(key(x),x) for x in rows],len(rows)//2)
        small = [x for x in rows if (key(x),x) < pivot]
        m = sum(1+len(g[x]) for x in small)
        if limit < m:
            rows = small
        elif limit < m+1+len(g[pivot[1]]):
            return pivot[1]
        else:
            limit -= m+1+len(g[pivot[1]])
            rows = [x for x in rows if pivot < (key(x),x)]
    return None


class Score:
    """Compare two formal differences without subtracting real labels."""
    __slots__ = ("u","v")

    def __init__(self,u,v):
        self.u,self.v = u,v

    def __lt__(self,other):
        return self.u+other.v < other.u+self.v

    def __eq__(self,other):
        return self.u+other.v == other.u+self.v


def solve(n,edges,starts,base=None,*,prediction=None):
    comp,g,seeds,rank = prepare(n,list(edges),starts)
    old = [None]*n
    if base is not None:
        if len(base) != n:
            raise ValueError("Check number of extra start labels")
        for u,v in enumerate(comp):
            z = base[u]
            if z is not None and (old[v] is None or z < old[v]):
                old[v] = z
    if prediction is None:
        return _pass(comp,g,seeds,old,rank,None,Work())
    if len(prediction) != n:
        raise ValueError("Check number of predicted labels")
    forecast = Work()
    _pass(comp,g,seeds,old,rank,prediction,forecast)
    # The first pass installed only walk lengths. Their use as starts
    # preserves every true distance. An exact first pass leaves no work
    # in the second heap. Otherwise the latter repairs all errors.
    result,repair = _pass(comp,g,seeds,old,rank,None,Work())
    forecast.repair = repair
    return result,forecast


def _pass(comp,g,seeds,old,rank,prediction,work):
    n = len(g)
    p = old[:]
    done = [False]*n
    h = BatchHeap(n)
    def label(x,z):
        return (z if prediction is None else Score(z,prediction[x]),rank[x])

    def key(x):
        return label(x,p[x])

    def offer(x,z):
        if not done[x] and (p[x] is None or z < p[x]):
            p[x] = z
            h.offer(x,Offset(key(x),()))
            work.offered += 1

    for x,z in enumerate(seeds):
        if z is not None:
            offer(x,z)
    for x,z in enumerate(old):
        if z is not None:
            work.setup += len(g[x])
            for y,w in g[x]:
                offer(y,z+w)

    def test(x,b):
        work.inspected += len(g[x])
        for y,w in g[x]:
            z = p[x]+w
            if not done[y] and (p[y] is None or z < p[y]):
                proposal = label(y,z)
                if key(x) < proposal and (b is None or proposal < b):
                    b = proposal
        return b

    while h:
        b = None
        found = []
        sizes = []
        while h and (b is None or h.best.key.x < b):
            k = min(1+len(found),h.size)
            rows = take(h,k,work)
            sizes.append(k)
            found.extend(rows)
            largest = max(map(key,rows))
            while rows:
                work.partitions += len(rows)
                x = crossing(rows,key,g,k)
                if x is None:
                    for v in rows:
                        b = test(v,b)
                    break
                cut = key(x)
                for v in rows:
                    if key(v) < cut:
                        b = test(v,b)
                if b is not None and b < cut:
                    break
                b = test(x,b)
                rows = [v for v in rows if cut < key(v)]
            if b is not None and b < largest:
                break
        accepted = []
        for x in found:
            if b is None or key(x) < b:
                done[x] = True
                old[x] = p[x]
                accepted.append(x)
            else:
                h.offer(x,Offset(key(x),()))
                work.restored += 1
        assert accepted and len(found) < 2*len(accepted)
        work.groups.append(accepted)
        work.trials.append(sizes)
        for x in accepted:
            work.relaxed += len(g[x])
            for y,w in g[x]:
                offer(y,p[x]+w)
        if prediction is None:
            assert (h.best.key.x if h else None) == b
    work.touches,work.links,work.cuts = h.touches,h.links,h.cuts
    return [old[c] for c in comp],work


def distances(n,edges,source=0,base=None,*,prediction=None):
    starts = [None]*n
    starts[source] = 0
    return solve(n,edges,starts,base,prediction=prediction)


def rooted(n,edges,source=0):
    """Use the first arc cost of a breadth-first tree as a forecast."""
    edges = list(edges)
    adj = [[] for _ in range(n)]
    for x,y,w in edges:
        adj[x].append((y,w))
    pred = [None]*n
    pred[source] = 0
    visit = [source]
    for x in visit:
        for y,w in adj[x]:
            if pred[y] is None:
                pred[y] = w if x == source else pred[x]
                visit.append(y)
    base = [None]*n
    base[source] = 0
    return solve(n,edges,[None]*n,base,prediction=[0 if z is None else z for z in pred])
