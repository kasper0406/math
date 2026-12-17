"""Graph traversals, exact differences and verification utilities."""
from functools import total_ordering


@total_ordering
class Price:
    __slots__ = ("p","q")

    def __init__(self,p,q=0):
        self.p,self.q = p,q

    def __lt__(self,b):
        return self.p+b.q<b.p+self.q

    def __eq__(self,b):
        return isinstance(b,Price) and self.p+b.q==b.p+self.q

    def __add__(self,b):
        if isinstance(b,Price):
            return Price(self.p+b.p,self.q+b.q)
        return Price(self.p+b,self.q)


def components(n, edges):
    """Strong components via two iterative depth-first traversals."""
    adj, rev = [[] for _ in range(n)], [[] for _ in range(n)]
    for x, y, _ in edges:
        adj[x].append(y)
        rev[y].append(x)
    order, seen = [], [False]*n
    for v in range(n):
        if seen[v]:
            continue
        seen[v] = True
        stack = [v]
        while stack:
            x = stack[-1]
            if not adj[x]:
                order.append(stack.pop())
            else:
                y = adj[x].pop()
                if not seen[y]:
                    seen[y] = True
                    stack.append(y)
    comp = [-1]*n
    for v in reversed(order):
        if comp[v] >= 0:
            continue
        comp[v] = v
        todo = [v]
        for x in todo:
            for y in rev[x]:
                if comp[y] < 0:
                    comp[y] = v
                    todo.append(y)
    return comp


def smaller(x,y):
    return x is not None and (y is None or x<y)


def minimum(a,b):
    if smaller(a,b):
        return a
    return b


def initial(g,s):
    """Minimum path cost among fewest hops from the set of starts."""
    u = list(s)
    line = [x for x,t in enumerate(s) if t is not None]
    h = [0]*len(g)
    for x in line:
        for y,w in g[x]:
            if u[y] is None:
                line.append(y)
                h[y] = h[x]+1
            if h[y]==h[x]+1:
                u[y] = minimum(u[y],u[x]+w)
    return u


def by_price(rows,u):
    """Any topological extension of key comparisons on adjacent endpoints."""
    n = len(rows)
    adj = [[] for _ in rows]
    deg = [0]*n
    for x,row in enumerate(rows):
        for y,w in row:
            a,b = (x,y) if (u[x],x)<(u[y],y) else (y,x)
            adj[a].append(b)
            deg[b] += 1
    line = [x for x in range(n) if not deg[x]]
    for x in line:
        for y in adj[x]:
            deg[y] -= 1
            if not deg[y]:
                line.append(y)
    assert len(line)==n
    return line


def need(ok,message):
    if not ok:
        raise AssertionError(message)


def check(g,s,d):
    """Check all inequalities, then certify attainment by tight paths."""
    line = []
    seen = [False]*len(g)
    for x,t in enumerate(s):
        if t is not None:
            need(d[x] is not None and d[x]<=t,"Start inequality")
            if d[x]==t:
                line.append(x)
                seen[x] = True
    for x in line:
        for y,w in g[x]:
            need(d[y] is not None and d[y]<=d[x]+w,"Arc inequality")
            if not seen[y] and d[y]==d[x]+w:
                line.append(y)
                seen[y] = True
    need(all(ok or t is None for ok,t in zip(seen,d)),"Unsupported price")


def tree_caps(order,kids,entry,eligible,subtree,far,active,down,up):
    """Subtree length bound and exact maximum candidate distance."""
    weight = 0
    for x in reversed(order):
        active[x] = entry[x]
        best = [(0,x)] if eligible[x] else []
        for y,w in kids[x]:
            if active[y]:
                active[x] = True
                weight += w
            if down[y]:
                best.append((w+down[y][0][0],y))
                best.sort(reverse=True)  # at most three pairs
                del best[2:]
        down[x] = best
    subtree[order[0]] = weight
    for x in order:
        best = down[x][:]
        if up[x] is not None:
            best.append((up[x],-1))
            best.sort(reverse=True)
        far[x] = best[0][0]
        assert far[x]<=subtree[x]
        for y,w in kids[x]:
            subtree[y] = weight if active[y] else subtree[x]+w
            t = next((v for v,z in best if z!=y),None)
            if t is not None:
                up[y] = t+w
