"""Exact directed bottleneck search with permanent DAG compression.

All uncertain edges have distinct identifiers. Opaque real keys use only
addition and comparison. Integer positions and graph counters are separate.
"""
from dataclasses import dataclass, field

from learn_slots import Key, CyclicSlots, scan
from walk_windows import components, heap_finish


@dataclass
class Work:
    stages: list = field(default_factory=list)
    probes: list = field(default_factory=list)
    core: int = 0
    refine: int = 0
    side: str = ''
    width: int = 0
    projected: list = field(default_factory=list)
    heap: bool = False
    arcs: int = 0


@dataclass(eq=False, frozen=True)
class Arc:
    key: Key
    num: int

    def __lt__(self, other):
        return self.key < other.key or (self.num < other.num and not other.key < self.key)


def select(items, i):
    """Deterministic rank selection on distinct arc IDs."""
    while len(items) > 24:
        med = []
        for j in range(0,len(items),5):
            row = sorted(items[j:j+5])
            med.append(row[len(row)//2])
        pivot = select(med,len(med)//2)
        smaller = [x for x in items if x < pivot]
        if len(smaller) == i:
            return pivot
        if len(smaller) > i:
            items = smaller
        else:
            i -= len(smaller)+1
            items = [x for x in items if pivot < x]
    return sorted(items)[i]


def topo(n, arcs):
    deg, adj = [0]*n, [[] for _ in range(n)]
    for x, y in arcs:
        deg[y] += 1
        adj[x].append(y)
    q = [x for x in range(n) if deg[x] == 0]
    for x in q:
        for y in adj[x]:
            deg[y] -= 1
            if deg[y] == 0:
                q.append(y)
    return q


def pack(n, fixed, unsure):
    """Peel nonterminal sources/sinks, then suppress directed degree-two paths."""
    out, src = [[] for _ in range(n)], [[] for _ in range(n)]
    for x,y in fixed:
        out[x].append(y)
        src[y].append(x)
    term = [False]*n
    for x,y,_ in unsure:
        term[x] = term[y] = True
    deg, rev = list(map(len,out)), list(map(len,src))
    discard = [not term[x] and (not deg[x] or not rev[x]) for x in range(n)]
    queue = [x for x in range(n) if discard[x]]
    for x in queue:
        for y in src[x]:
            deg[y] -= 1
            if not deg[y] and not discard[y] and not term[y]:
                discard[y] = True
                queue.append(y)
        for y in out[x]:
            rev[y] -= 1
            if not rev[y] and not discard[y] and not term[y]:
                discard[y] = True
                queue.append(y)
    kept = [v for v in range(n) if not discard[v] and (term[v] or deg[v]+rev[v] > 2)]
    ids = [-1]*n
    for i,x in enumerate(kept):
        ids[x] = i
    simple = []
    for x in kept:
        for y in out[x]:
            if discard[y]:
                continue
            while ids[y] == -1:
                y = next(z for z in out[y] if not discard[z])
            simple.append((ids[x],ids[y]))
    return len(kept),simple,[(ids[x],ids[y],e) for x,y,e in unsure],ids


def groups(items, limit):
    """Recursively split into ordered groups of at most limit items."""
    if len(items) <= limit:
        yield items
        return
    pivot = select(items,len(items)//2)
    yield from groups([a for a in items if a < pivot],limit)
    yield from groups([a for a in items if not a < pivot],limit)


def pivotal(n, fixed, blocks):
    """First cyclic block by the source peeling version of Eppstein's scan."""
    count = [0]*n
    out = [[] for _ in range(n)]
    for x,y in fixed:
        count[y] += 1
        out[x].append((y,-1))
    for j,row in enumerate(blocks):
        for x,y,_ in row:
            count[y] += 1
            out[x].append((y,j))
    live = [True]*n
    waiting = [x for x in range(n) if not count[x]]
    size = n
    for j in reversed(range(len(blocks))):
        for x in waiting:
            size -= 1
            live[x] = False
            for y,t in out[x]:
                if t <= j:
                    count[y] -= 1
                    if count[y] == 0:
                        waiting.append(y)
        if not size:
            return None if j+1 == len(blocks) else j+1
        waiting = []
        for x,y,_ in blocks[j]:
            if live[x]:
                count[y] -= 1
                if count[y] == 0:
                    waiting.append(y)
    return 0  # permanent subgraph alone is acyclic


def refine(n, fixed, unsure, upper, work):
    """Eppstein's tower refinement restricted to the remaining graph."""
    initial = len(unsure)
    alpha = 1
    while True:
        work.refine += 1
        # Avoid materializing tower integers beyond the input size.
        alpha = min(initial,1 << min(initial.bit_length(),alpha))
        limit = (initial+alpha-1)//alpha
        blocks = list(groups([e for _,_,e in unsure],limit))
        # Each unresolved arc takes one binary search on the bucket ends.
        ends = [max(row) for row in blocks]
        from bisect import bisect_left
        bins = [[] for row in blocks]
        for x,y,e in unsure:
            bins[bisect_left(ends,e)].append((x,y,e))
        j = pivotal(n,fixed,bins)
        if j is None:
            return upper
        if len(bins[j]) == 1:
            return bins[j][0][2]
        for p in range(j):
            fixed.extend((x,y) for x,y,_ in bins[p])
        unsure = bins[j]


def bottleneck(n, edges, work=None, attempt=None, *, chain_cap=0):
    """Return (first cyclic Arc or None, early application result or None).
    Input triples (u,v,Key). Optional attempt runs only once.
    """
    if work is None:
        work = Work()
    active = [(x,y,Arc(w,i)) for i,(x,y,w) in enumerate(edges)]
    fixed, lower, upper = [], None, None
    while active:
        q = len(active)
        size = n+len(fixed)+q
        work.stages.append((n,len(fixed),q))
        if size > 26*q and fixed:
            work.core = size
            if attempt is not None and lower is not None:
                answer = attempt(lower.key)
                if answer is not None:
                    return None,answer
            if chain_cap:
                from tail_paths import finish
                done,answer = finish(n,fixed,active,upper,work,chain_cap,topo,select)
                if done:
                    return answer,None
            return refine(n,fixed,active,upper,work),None
        pivot = select([e for _,_,e in active],q//2)
        accept = [(x,y) for x,y,e in active if not pivot < e]
        if len(topo(n,fixed+accept)) < n:
            upper = pivot
            active = [a for a in active if a[2] < pivot]
        else:
            lower = pivot
            fixed.extend(accept)
            active = [a for a in active if pivot < a[2]]
        if active:
            n,fixed,active,_ = pack(n,fixed,active)
    return upper,None


def minimum_bottleneck(n, edges, work=None, *, chain_cap=0):
    """Minimum over cycles of their maximum Key. None denotes a DAG.
    A tied answer can be returned without recovering the pivotal identifier.
    """
    edges = list(edges)
    def equality(t):
        low = [(x,y) for x,y,key in edges if not t < key]
        return t if len(topo(n,low)) < n else None

    pivot, hit = bottleneck(n,edges,work,equality,chain_cap=chain_cap)
    return hit if pivot is None else pivot.key

def times(x,k):
    total = 0
    for _ in range(k):
        total += x
    return total


def probe(n, edges, starts, h, cut, c, factor, work):
    """Solve on the strict DAG. Then, if needed, try slots of width cut/c."""
    adj = [[] for _ in range(n)]
    light = []
    for x,y,w in edges:
        if Key(h[x]+w,h[y]) < cut:
            adj[x].append((y,w))
            light.append((x,y))
    order = topo(n,light)
    assert len(order) == n
    d = list(starts)
    for x in order:
        if d[x] is not None:
            for y,w in adj[x]:
                z = d[x]+w
                if d[y] is None or z < d[y]:
                    d[y] = z
    if all(d[x] is None or (d[y] is not None and not d[x]+w < d[y]) for x,y,w in edges):
        work.probes.append("dag")
        return d
    s = min((v for v in range(n) if starts[v] is not None),key=starts.__getitem__)
    if not Key(0) < cut:
        # Handles zero spread, including a provisional cut tied at zero.
        rows = [[(Key(v+starts[s],h[s]),Key(v+starts[s],h[s],True))] for v in h]
        labels,gap = scan(edges,starts,rows)
        work.probes.append("nonpositive" if gap else "points")
        return None if gap else labels

    # Anchor the error at the cheapest starting cost. Work at c times the
    # scale to avoid division. The pivot itself is the pair cut.p minus cut.q.
    R = c*factor
    rows = []
    for x in range(n):
        pos = times(h[x]+starts[s],c)+times(cut.q,R)
        neg = times(h[s],c)+times(cut.p,R)
        row = []
        for _ in range(2*R+1):
            end = Key(pos+cut.p,neg+cut.q)
            row.append((Key(pos,neg),end))
            pos, neg = end.p,end.q
        rows.append(row)
    scaled = [(x,y,times(w,c)) for x,y,w in edges]
    try:
        labels,gap = scan(scaled,[None if z is None else times(z,c) for z in starts],rows)
    except CyclicSlots:
        work.probes.append("cycle")
        return None
    if gap is not None:
        work.probes.append("miss")
        return None
    # Recover unscaled distances by following tight arcs from tight starts.
    work.probes.append("slots")
    tight = [[] for _ in range(n)]
    for (x,y,w),(_,_,v) in zip(edges,scaled):
        if labels[x] is not None and labels[x]+v == labels[y]:
            tight[x].append((y,w))
    a = [z if z is not None and times(z,c) == labels[i] else None for i,z in enumerate(starts)]
    todo = [i for i,z in enumerate(a) if z is not None]
    for x in todo:
        for y,w in tight[x]:
            if a[y] is None:
                a[y] = a[x]+w
                todo.append(y)
    assert all((v is None and z is None) or (v is not None and times(v,c) == z)
               for v,z in zip(a,labels))
    return a


def solve(n, edges, starts, h, *, c=1, factor=None, fallback=True, chain_cap=0):
    """Arbitrary guesses h. Fixed integers 1 <= c <= factor.
    No correctness assumption on h or feedback rank. None means infinity.
    """
    if factor is None:
        factor = c
    if not (isinstance(c,int) and isinstance(factor,int) and 1 <= c <= factor):
        raise ValueError("Choose positive integers with c <= factor")
    if n < 1 or len(starts) != n or len(h) != n:
        raise ValueError("Invalid input shape")
    edges = list(edges)
    if any(w < 0 for x,y,w in edges):
        raise ValueError("Negative weight")
    work = Work()
    if all(z is None for z in starts):
        return [None]*n,work
    comp = components(n,[(x,y,w) for x,y,w in edges if not 0 < w])
    seeds = [None]*n
    for v,z in enumerate(starts):
        x = comp[v]
        if z is not None and (seeds[x] is None or z < seeds[x]):
            seeds[x] = z
    arcs = [(comp[x],comp[y],w) for x,y,w in edges if comp[x]!=comp[y]]
    keys = [(x,y,Key(h[x]+w,h[y])) for x,y,w in arcs]

    def attempt(t):
        return probe(n,arcs,seeds,h,t,c,factor,work)

    answer = None
    order = topo(n,[(x,y) for x,y,_ in arcs])
    if len(order) == n:
        adj = [[] for _ in range(n)]
        for x,y,w in arcs:
            adj[x].append((y,w))
        answer = list(seeds)
        for x in order:
            if answer[x] is not None:
                for y,w in adj[x]:
                    z = answer[x]+w
                    if answer[y] is None or z < answer[y]:
                        answer[y] = z
        work.probes.append("dag")
    else:
        pivot,answer = bottleneck(n,keys,work,attempt,chain_cap=chain_cap)
        if answer is None:
            assert pivot is not None
            answer = attempt(pivot.key)
    if answer is None:
        if not fallback:
            raise ValueError("Probe failed outside the spread promise")
        answer,_ = heap_finish(n,arcs,seeds,False,work)
    return [answer[comp[x]] for x in range(n)],work
