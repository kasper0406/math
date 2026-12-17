"""Independent oracle, opaque test costs and input families."""
from functools import total_ordering
from heapq import heappop, heappush
from random import Random


def oracle(n, edges, initial):
    # Independent comparison heap. This function is never used by the solver.
    g = [[] for _ in range(n)]
    for x, y, w in edges:
        g[x].append((y, w))
    d = list(initial)
    q = []
    for x, z in enumerate(initial):
        if z is not None:
            heappush(q, (z, x))
    while q:
        z, x = heappop(q)
        if z != d[x]:
            continue
        for y, w in g[x]:
            if d[y] is None or z+w < d[y]:
                d[y] = z+w
                heappush(q, (d[y], y))
    return d


@total_ordering
class Cost:
    """Addition, comparisons and zero only. No hashing or numeric conversion."""
    def __init__(self,v):
        self.v = v

    @staticmethod
    def read(o):
        if isinstance(o,Cost):
            return o.v
        if type(o) == int and o == 0:
            return 0
        raise TypeError

    def __add__(self,o):
        return Cost(self.v+self.read(o))

    __radd__ = __add__

    def __lt__(self,o):
        return self.v < self.read(o)

    def __eq__(self,o):
        return self.v == self.read(o)


def data(E,s,tree,opaque):
    if not opaque:
        return E,s,tree
    return ([(x,y,Cost(w)) for x,y,w in E],[Cost(t) if t is not None else None for t in s],
            None if tree is None else [(x,y,Cost(w)) for x,y,w in tree])


def values(d):
    return [t.v if isinstance(t,Cost) else t for t in d]


def both(E):
    return E+[(y,x,w) for x,y,w in E]


def hub(N,symmetric):
    r = Random(234)
    q = 10**8
    pi = list(range(1,2*N+1))
    r.shuffle(pi)
    E = []
    s = [13*q]+[None]*(2*N)
    for i in range(N):
        a,b = pi[2*i:2*i+2]
        if i>=N//3:
            E.append((0,a,6*q))
        E.append((a,b,1))
        if i:
            w = 1 if (i//4)%2 else 2
            E.extend([(pi[2*i-2],a,w),(pi[2*i-1],b,3-w)])
        s[a],s[b] = 10*q+r.randrange(q),10*q+r.randrange(q)
    s[pi[0]] = 0
    starts = [(len(s),x,t+1) for x,t in enumerate(s)]
    return len(s)+1,both(E)+(both(starts) if symmetric else starts),[None]*len(s)+[0]


def saw(k,b=8):
    n = k*b+3
    path = [2]+[3+j*b+i for j in reversed(range(k)) for i in range(b)]
    E = [(0,1,1),(0,2,10)]+[(0,i,5*n+4*i) for i in path[1:]]
    E.extend((x,y,1) for x,y in zip(path,path[1:]))
    return n,both(E),[0]+[None]*(n-1)


def ring_parameters(k, b, seed):
    assert k >= 3 and b >= 1
    order = list(range(k))
    Random(seed).shuffle(order)
    p = k*k*(b+1)
    h = [(64*p*p) << (6*j) for j in order]
    return p, h


def ring_graph(k, b, p, h):
    edges = []
    for i in range(k):
        j = (i+1) % k
        u = k+i*(b+1)
        v = k+j*(b+1)
        edges.append((i, j, 1))
        edges.append((i, u, h[i]))
        edges.extend((x, x+1, p) for x in range(u, u+b))
        edges.append((u+b, v+b, abs(h[i]-h[j])-(b+1)*p))
    return k*(b+2), edges


def separated(k, b=1, seed=17):
    """Degree-three cyclic graph of k separated blocks of b+1 sites."""
    p, h = ring_parameters(k, b, seed)
    return ring_graph(k, b, p, h)


def control(k,length=48,decoys=True):
    # A slow prefix in front of separated(k). All provisional prices
    # after its second link can remain much higher than the true prefix.
    n,E = separated(k)
    P = 32*max(w for _,_,w in E)
    s = n
    row = list(range(n,n+length))+[0]
    for i,x in enumerate(row[:-1]):
        if i==0 or decoys:
            E.extend((x,y,(10*length-2*i)*P) for y in reversed(row[i+2:]))
    E.extend((x,y,P) for x,y in zip(row,row[1:]))
    return n+length,both(E),s


def multi(k):
    n,A,s = control(k)
    # Give the cycle many entrances, including two distinct corridor sites.
    T = min(w for x,y,w in A if x==s)
    A += both([(n-1,x,T) if x%2 else (n-2,x,T+T) for x in range(1,k)])
    return n,A,s


def outlier(k):
    n,A,s = multi(k)
    w,y = max((w,y) for x,y,w in A if x<k and k<=y<3*k)
    A += both([(s,y,1000000*w)])
    return n,A,s


def rails(t):
    # Units scaled by 20t. The two rows have distinct sides in a bipartition.
    a,b = [2],[3]
    side = [-1,-1,0,1]
    unit = 20*t
    E = [(0,1,unit//4),(0,2,2*unit),(0,3,2*unit)]
    for j in range(1,t+1):
        for line in (a,b):
            x = line[-1]
            for i in range(4):
                y = len(side)
                side.append(1-side[x])
                E.append((x,y,3*unit+4*(j-1)+i+1))
                x = y
            line.append(x)
        E.extend([(a[j-1],b[j],5*unit),(b[j],a[j],5*unit)])
    for c in (0,1):
        E += [(0,x,100*t*unit) for x in range(4,len(side)) if side[x]==c]
    # Keep even the cheap pendant in the physical block. This arc
    # never helps and is filtered out of the cheap BFS.
    E.append((1,2,100*t*unit))
    return len(side),both(E),[0]+[None]*(len(side)-1),a,b


def ramp(t):
    m,E,s,a,b = rails(t)
    unit = 20*t
    # Keep the pendant, but give it a neighbor whose label it alone lowers.
    E = [(x,y,(30*t*unit if min(x,y)==0 and max(x,y)>=2 else w))
         for x,y,w in E]
    v = m
    path = list(range(v+1,v+2+4*t))
    add = [(0,v,30*t*unit),(1,v,unit//4)]
    for bit in (0,1):
        for i in range(bit,len(path),2):
            add.append((0,path[i],(2 if i==0 else 40*t+4*i+bit*30*t)*unit))
    add.extend((x,y,unit) for x,y in zip(path,path[1:]))
    add.extend((path[-1],x,2*unit) for x in (2,3))
    n = path[-1]+1
    return n,E+both(add),[0]+[None]*(n-1),a,b,path
