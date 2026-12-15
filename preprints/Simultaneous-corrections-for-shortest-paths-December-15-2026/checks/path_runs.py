"""Adaptive trials along tight arcs, with no supplied distance predictions.

Arcs are (tail,head,cost). Each finite seed starts a walk and None means absent.
The order and run lengths refer to the zero-component contraction.
"""
from dataclasses import dataclass, field

from profile_batches import BatchHeap, Offset
from walk_windows import components


@dataclass
class Work:
    order: list = field(default_factory=list)
    runs: list = field(default_factory=list)
    trials: list = field(default_factory=list)  # guessed, accepted, trial mass, accepted mass
    inspections: int = 0
    heap_visits: int = 0
    links: int = 0
    cuts: int = 0


def prepare(n,edges,seeds):
    if n < 1 or len(seeds) != n or any(w < 0 for _,_,w in edges):
        raise ValueError("Check graph size, starting costs and nonnegative lengths")
    comp = components(n,[(x,y,w) for x,y,w in edges if not 0 < w])
    g = [[] for _ in range(n)]
    starts = [None]*n
    for x,z in enumerate(seeds):
        v = comp[x]
        if z is not None and (starts[v] is None or z < starts[v]):
            starts[v] = z
    indeg = [0]*n
    for x,y,w in edges:
        u,v = comp[x],comp[y]
        if u != v:
            g[u].append((v,w))
            if not 0 < w:
                indeg[v] += 1
    todo = [x for x in range(n) if indeg[x] == 0]
    rank = [-1]*n
    for i,x in enumerate(todo):
        rank[x] = i
        for y,w in g[x]:
            if not 0 < w:
                indeg[y] -= 1
                if not indeg[y]:
                    todo.append(y)
    assert len(todo) == n
    return comp,g,starts,rank


def shortest(n,edges,seeds):
    comp,g,pending,rank = prepare(n,list(edges),seeds)
    work = Work()
    out,proposed = [None]*n,[None]*n
    heap = BatchHeap(n)
    # Offset supplies the heap's distinguished deletion marker. Live keys
    # compare lexicographically since adding the empty tuple is the identity.
    def insert(x):
        heap.offer(x,Offset((pending[x],rank[x]),()))

    for v,z in enumerate(pending):
        if z is not None:
            insert(v)
    length = 0
    while heap:
        path = []
        spent = 0
        x = heap.best.v
        value = pending[x]
        while True:
            path.append(x)
            proposed[x] = value
            # Include the last vertex but postpone scanning its row.
            if spent+1+len(g[x]) >= length+1:
                break
            spent += 1+len(g[x])
            best = None
            work.inspections += len(g[x])
            for y,w in g[x]:
                if out[y] is None and proposed[y] is None:
                    key = (value+w,rank[y],y)
                    if best is None or key < best:
                        best = key
            if best is None:
                break
            value,_,x = best

        # Remove every old finite label in the trial. The trial's first
        # vertex is always live, so the batch is nonempty.
        heap.discard([x for x in path if pending[x] is not None])
        barrier = heap.best.key.x if heap else None
        for x in path:
            if pending[x] is not None and pending[x] < proposed[x]:
                key = (pending[x],rank[x])
                if barrier is None or key < barrier:
                    barrier = key
        for x in path[:-1]:
            work.inspections += len(g[x])
            for y,w in g[x]:
                if out[y] is not None:
                    continue
                z = proposed[x]+w
                if proposed[y] is None or z < proposed[y]:
                    key = (z,rank[y])
                    if barrier is None or key < barrier:
                        barrier = key

        accepted = 0
        mass = 0
        for x in path:
            if barrier is not None and not (proposed[x],rank[x]) < barrier:
                break
            out[x] = proposed[x]
            work.order.append(x)
            mass += 1+len(g[x])
            accepted += 1
        assert accepted
        work.trials.append((len(path),accepted,spent+1,mass))
        for x in path[accepted:]:
            if pending[x] is not None:
                insert(x)
        for x in path:
            proposed[x] = None

        # An interrupted trial must end a true run. For a full trial
        # compare the best last-row offer with the exact next heap key.
        last = path[accepted-1]
        follow = None
        for x in path[:accepted]:
            work.inspections += len(g[x])
            for y,w in g[x]:
                if out[y] is not None:
                    continue
                z = out[x]+w
                if pending[y] is None or z < pending[y]:
                    pending[y] = z
                    insert(y)
                if x == last:
                    key = (z,rank[y])
                    if follow is None or key < follow:
                        follow = key
        length += accepted
        if heap and follow == heap.best.key.x:
            assert accepted == len(path) and mass >= length-accepted+1
        else:
            work.runs.append(length)
            length = 0
    work.heap_visits = heap.touches
    work.links,work.cuts = heap.links,heap.cuts
    return [out[comp[x]] for x in range(n)],work


def distances(n,edges,source=0):
    starts = [None]*n
    starts[source] = 0
    return shortest(n,edges,starts)
