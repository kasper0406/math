"""An exact screening reduction for general nonnegative directed distances."""
from dataclasses import dataclass, field
from delayed_rows import tree, repair
from relay_waves import better, work
from relay_lift import component
from window_reduction import by_components


@dataclass
class Screen:
    violations: int = 0
    arcs: int = 0
    live: int = 0
    components: list = field(default_factory=list)
    heap: int = 0
    cap: int = 0
    queries: int = 0


def prune(g,d,*,steps=1):
    """d must be walk upper prices no higher than the supplied starts.
    Use None for unreachable vertices. Return improving starts and retained arcs.
    """
    q = [None]*len(g)
    a = None
    for x,row in enumerate(g):
        if d[x] is None:
            continue
        for y,w in row:
            if a is None or w<a:
                a = w
            z = d[x]+w
            if z<d[y] and better(z,q[y]):
                q[y] = z
    reach = [x for x,t in enumerate(q) if t is not None]
    if not reach:
        return q,[],[None]*len(g)
    first = min(q[x] for x in reach)
    low = [None]*len(g)
    for x in reach:
        low[x] = first
    for x in reach:
        for y,w in g[x]:
            if low[y] is None:
                low[y] = low[x]+a
                reach.append(y)
    for _ in range(steps):
        new = q[:]
        for x in reach:
            for y,w in g[x]:
                z = low[x]+w
                if better(z,new[y]):
                    new[y] = z
        low = new
    # Retain exactly the reachable part of the filtered graph.
    live = [z is not None for z in q]
    todo = [x for x,z in enumerate(q) if z is not None]
    arcs = []
    for x in todo:
        for y,w in g[x]:
            if low[x]+w<d[y]:
                arcs.append((x,y,w))
                if not live[y]:
                    live[y] = True
                    todo.append(y)
    return q,arcs,low


def solve(n,edges,seeds,*,initial=None,steps=1,warm=(),cap=True):
    """Optional initial vector requires witnessed prices and coverage of the starts."""
    g = [[] for _ in range(n)]
    for x,y,w in edges:
        if w<0:
            raise ValueError("nonnegative lengths required")
        g[x].append((y,w))
    d = tree(g,seeds) if initial is None else list(initial)
    q,arcs,low = prune(g,d,steps=steps)
    stats = Screen(sum(z is not None for z in q),len(arcs),
                   sum(z is not None for z in low))

    def solve_local(k,e,c):
        st = work(k)
        stats.components.append((k,len(e)))
        a = min(w for _,_,w in e)
        if a>0 and all(w<=a+a for _,_,w in e):
            out = component(k,e,c,st,cap=cap,warm=warm)
            stats.cap += int(st.fallback)
            stats.queries += st.lookups
            return out
        stats.heap += k
        local = [[] for _ in range(k)]
        for x,y,w in e:
            local[x].append((y,w))
        st.pops = 0
        repair(local,c,st)
        return c
    if stats.violations:
        result = by_components(n,arcs,q,solve_local)
        for x,z in enumerate(result):
            if z is not None and z<d[x]:
                d[x] = z
    return d,stats
