"""Sparse changes by two circular sweeps. The old prices must be closed.
The modulus and levels use only integer indices. Cost values are opaque.
"""
from gate_tree import improves, Work
from delayed_rows import tree, repair


class Layers:
    def __init__(self,levels,rows):
        # Levels must be word-size integers. Gaps need not be one.
        self.depth = list(levels)
        self.rows = rows
        n = len(rows)
        if len(levels)!=n:
            raise ValueError("one level per vertex")
        for x,row in enumerate(rows):
            for y,w in row:
                if levels[y]<=levels[x] or w<0:
                    raise ValueError("levels must increase, lengths must be nonnegative")
        self.price = [None]*n
        self.pending = [False]*n
        self.trials = []

    def project(self,d,offers):
        """Return (vertex,new price) pairs without mutating d.
        offers is a list of (vertex,finite price) pairs.
        """
        self.trials = []
        if not offers:
            return []
        L = 1 << (len(offers)-1).bit_length()
        while True:
            here = [[] for _ in range(L)]
            future = [[] for _ in range(L)]
            active = []
            work = 0

            def put(x,z,at):
                if not improves(z,d[x]) or not improves(z,self.price[x]):
                    return
                if self.price[x] is None:
                    active.append(x)
                self.price[x] = z
                if not self.pending[x]:
                    self.pending[x] = True
                    i = self.depth[x] % L
                    (here if at<i else future)[i].append(x)

            for x,z in offers:
                put(x,z,-1)
            for _ in range(2):
                for i,bucket in enumerate(here):
                    for x in bucket:
                        self.pending[x] = False
                        work += 1+len(self.rows[x])
                        if work>2*L:
                            break
                        for y,w in self.rows[x]:
                            put(y,self.price[x]+w,i)
                    if work>2*L:
                        break
                if work>2*L:
                    break
                here,future = future,[[] for _ in range(L)]
            ok = work<=2*L and not any(here)
            self.trials.append((L,min(work,2*L),ok))
            result = [(x,self.price[x]) for x in active] if ok else None
            for x in active:
                self.price[x] = None
                self.pending[x] = False
            if ok:
                return result
            L *= 2

    def batch(self,d,offers):
        result = self.project(d,offers)
        for x,z in result:
            d[x] = z
        return [x for x,z in result]


class Forest:
    """Each parent link may have either direction, or both, with arbitrary lengths.
    Rows are lists of (head, length). Levels are depths in the underlying forest.
    """
    def __init__(self,depth,rows):
        up = [[] for _ in rows]
        down = [[] for _ in rows]
        parent = [None]*len(rows)
        for x,row in enumerate(rows):
            for y,w in row:
                if abs(depth[y]-depth[x])!=1:
                    raise ValueError("need tree depths")
                u,v = (x,y) if depth[x]>depth[y] else (y,x)
                if parent[u] not in (None,v):
                    raise ValueError("two parents")
                parent[u] = v
                (up if u==x else down)[x].append((y,w))
        self.up = Layers([-t for t in depth],up)
        self.down = Layers(depth,down)

    def batch(self,d,offers):
        # Both passes are relative to the same old vector.
        return self.down.batch(d,self.up.project(d,offers))


def solve(n,edges,seeds,depth,selected,cap=True):
    """selected[i] designates free forest arcs. All remaining arcs are charged."""
    rows = [[] for _ in range(n)]
    rest = [[] for _ in range(n)]
    full = [[] for _ in range(n)]
    for i,(x,y,w) in enumerate(edges):
        if w<0:
            raise ValueError("negative length")
        full[x].append((y,w))
        (rows if selected[i] else rest)[x].append((y,w))
    ix = Forest(depth,rows)
    d = [None]*n
    st = Work(visits=[0]*n)
    budget = 3*(n+len(edges))+n*n.bit_length()
    asks = [(x,z) for x,z in enumerate(tree(full,seeds)) if z is not None]
    while asks:
        changed = ix.batch(d,asks)
        st.groups.append(len(changed))
        asks = []
        for x in changed:
            st.visits[x] += 1
            st.volume += 1+len(full[x])
            if cap and st.volume>budget:
                repair(full,d,st)
                return d,st
            for y,w in rest[x]:
                if improves(d[x]+w,d[y]):
                    asks.append((y,d[x]+w))
    return d,st

def automatic(n,edges,seeds,cap=True):
    """Use a spanning forest of the initial violations, ignoring orientation.
    Include all available arcs on its tree edges. Use breadth-first order.
    """
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w<0:
            raise ValueError("negative length")
        g[x].append((y,w))
    a = tree(g,seeds)
    adj = [[] for _ in g]
    for x,y,w in edges:
        if a[x] is not None and a[x]+w<a[y]:
            adj[x].append(y)
            adj[y].append(x)
    depth = [0]*n
    parent = [None]*n
    for root in range(n):
        if parent[root] is not None:
            continue
        parent[root] = root
        queue = [root]
        for x in queue:
            for y in adj[x]:
                if parent[y] is None:
                    parent[y] = x
                    depth[y] = depth[x]+1
                    queue.append(y)
    selected = [x!=y and (parent[y]==x or parent[x]==y) for x,y,_ in edges]
    return solve(n,edges,seeds,depth,selected,cap)
