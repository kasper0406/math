"""Bounded degree obstructions. All test arcs have weight one unless specified."""
from fractions import Fraction


class Builder:
    def __init__(self):
        self.edges = []
        self.starts = []

    def node(self,price=None):
        self.starts.append(price)
        return len(self.starts)-1

    def link(self,x,y):
        self.edges.append((x,y,1))

    def extend(self,x,k):
        for _ in range(k):
            y = self.node()
            self.link(x,y)
            x = y
        return x

    def fan(self,root,h,reverse=False):
        layer = [root]
        for _ in range(h):
            nxt = []
            for x in layer:
                for _ in range(2):
                    y = self.node()
                    if reverse:
                        self.link(y,x)
                    else:
                        self.link(x,y)
                    nxt.append(y)
            layer = nxt
        return layer

    def graph(self):
        return len(self.starts),self.edges,self.starts


def rails(h):
    """Two rails, a costly return and one launch per position.
    Input order alone fixes the automatic cycle decomposition.
    """
    B = Builder()
    k = 1<<h
    r,t = B.node(),B.node()
    B.link(r,t)
    leaves = B.fan(B.extend(t,3*k),h)
    B.link(t,r)
    left = [B.node() for _ in range(k)]
    right = [B.node() for _ in range(k)]
    for i in range(k):
        x,y = B.node(Fraction(i,4*k)),B.node()
        B.link(leaves[i],x)
        B.link(x,left[i])
        B.link(x,right[i])
        B.link(x,y)
        B.link(y,x)
        B.link(left[i],r if not i else left[i-1])
        B.link(right[i],r if i+1==k else right[i+1])
    return B.graph(),left,right


def balanced(h,b):
    # First fix the cheapest end offer so the return path stays settled.
    batches = [[0]]
    todo = [(1,1<<h)]
    while todo:
        l,r = todo.pop()
        if r==l:
            continue
        take = min(r-l,b)
        ids = [l+((r-l+1)*i)//(take+1)-1 for i in range(1,take+1)]
        batches.append(ids)
        for j in ids:
            todo.append((l,j))
            l = j+1
        todo.append((l,r))
    return batches


def merge(h,decoy=False,perm=None):
    """Origins enter the leaves of a merge tree with a long common suffix.
    A cheap start beyond its root has a long path back to every origin.
    """
    B = Builder()
    k = 1<<h
    r = B.node(0)
    hub = B.node()
    B.link(B.extend(hub,8*h+8),r)
    targets = B.fan(hub,h,True)
    leaves = B.fan(B.extend(r,8*k),h)
    for i,x in enumerate(leaves):
        y = B.node(k+(i if perm is None else perm[i]))
        B.link(x,y)
        B.link(y,targets[i])
        if decoy:
            B.starts[targets[i]] = 5*k
    return B.graph()


def screen(h,q,perm=None):
    """Hide the common merge behind q private steps with expensive decoys."""
    B = Builder()
    k = 1<<h
    root = B.node(0)
    hub = B.node()
    B.link(B.extend(hub,8*h+8),root)
    tips = B.fan(hub,h,True)
    for i,x in enumerate(tips):
        B.starts[x] = 5*k
        for j in range(q-1,0,-1):
            t = B.node(5*k)
            B.link(t,x)
            x = t
        p = k+(i if perm is None else perm[i])
        B.link(B.node(p),x)
    targets = len(B.starts)-1
    leaves = B.fan(B.extend(root,8*k),(targets-1).bit_length())
    for i,x in enumerate(leaves):
        B.link(x,1+i%targets)
    return B.graph()


def wrap(n,edges,seeds,reverse=False):
    """Two auxiliary vertices force screening to preserve every internal arc.
    The original vertices keep their order and names, with one common shift.
    """
    s,b = n,n+1
    a = min(w for _,_,w in edges)
    M = a+a
    for _,_,w in edges:
        M += w+w
    for z in seeds:
        if z is not None:
            M += z
    out = list(edges)
    def link(x,y,w):
        out.append((x,y,w))
        if reverse:
            out.append((y,x,w))
    link(s,b,a)
    for x,z in enumerate(seeds):
        link(s,x,M+M)
        if z is not None:
            link(b,x,M+z)
    return (n+2,out,[None]*n+[0,None]),a+M
