"""Finite-direction check for the gap-minor derivative at 2. Standard library only."""
from random import Random
from path import factor, pair, tr, mm, vp, kron_with_identity, Q
from hall import masses, bases


# Measure exponents in units of 1/N. No non-leading integer minor can
# overtake a leading one at t=1/N when each direction is in [-3,3].
# Indeed two size-k minors differ in shift by at most 12k <= 48.
N = 64
lengths = (1,2,1)


def weighted_smith(m,left,right):
    """Eliminate diag(2^(left/N)) m diag(2^(right/N)) using integer arithmetic.
    left and right remain attached to their own rows and columns.
    Clearing the unscaled pivot denominator adds only its integer valuation.
    """
    assert len(left)==len(m) and len(right)==len(m[0])
    offset,values = 0,[]
    while left and right:
        best = min(((N*vp(x,2)+left[i]+right[j],i,j)
                    for i,row in enumerate(m) for j,x in enumerate(row) if x),default=None)
        if best is None:
            break
        val,i,j = best
        values.append(offset+val)
        pivot = m[i][j]
        offset -= N*vp(pivot,2)
        m = [[pivot*x - row[j]*m[i][k] for k,x in enumerate(row) if k!=j]
             for h,row in enumerate(m) if h!=i]
        left = left[:i]+left[i+1:]
        right = right[:j]+right[j+1:]
    assert sorted(values)==values
    return values


def det(m):
    if not m:
        return 1
    return sum((-1)**i * x * det([row[:i]+row[i+1:] for row in m[1:]])
               for i,x in enumerate(m[0]))


def adj(m):
    assert det(m)%2
    return tr([[(-1)**(i+j)*det([row[:j]+row[j+1:] for h,row in enumerate(m) if h!=i])
                for j in range(len(m))] for i in range(len(m))])


def change(p,rng):
    maps = bases(p)
    t = maps[rng.randrange(len(maps))]
    return [[(row>>i&1) + 2*rng.randint(-1,1) for i in range(len(p))] for row in t]


def derivative(exps,after,p):
    assert len(p)==len(after)==len(exps)
    return Q(sum(w*(N*s-t) for w,s,t in zip(p,sorted(exps),after)),sum(p))


def average(p,z):
    return Q(sum(x*y for x,y in zip(p,z)),sum(p))


def leaf(a,t,p,z):
    # A(t) = diag(2^a) t^{-1} diag(2^(z/N)). Dropping the odd
    # determinant of t leaves all Smith exponents unchanged.
    e = weighted_smith(adj(t),[x*N for x in a],z)
    slope = derivative(a,e,sorted(p,reverse=True))
    assert slope == -average(p,z)
    return slope


def support_slope(u,q,z):
    """Branch 1. Minimize weighted column maxima over all adapted M bases."""
    n = len(q)
    support = [sum((x&1)<<i for i,x in enumerate(row)) for row in u]
    # The passive dimension equals the leaf dimension n for our examples.
    heights = {r:max(z[i//n] for i,v in enumerate(support) if (r&v).bit_count()%2)
               for r in range(1,1<<n)}
    best = min(sum(w*heights[r] for w,r in zip(q,t)) for t in bases(q))
    return Q(best,sum(q))


def gap_slope(u,q,z):
    """Branch 2. Sum top-row weights over the strict middle Smith gaps."""
    n = len(q)
    support = [sum((x&1)<<i for i,x in enumerate(row)) for row in u]
    order = sorted(range(n),key=lambda j:-q[j])
    row_order = sorted(range(n*n),key=lambda i:-z[i//n])
    mask = value = 0
    for j,k in enumerate(order):
        mask |= 1<<k
        gap = q[k]-(q[order[j+1]] if j+1<n else 0)
        if gap:
            space = {0}
            for i in row_order:
                row = support[i]&mask
                if row not in space:
                    value += gap*z[i//n]
                    space |= {row^r for r in space}
            assert len(space)==1<<(j+1)
    return Q(value,sum(q))


def one(x,t,s,z,w):
    a,u,b,v,c=x
    p,q,r=[masses(t0,l) for t0,l in zip((a,b,c),lengths)]
    n=len(p)
    au=mm(kron_with_identity(t,n),u)
    dv=mm(kron_with_identity(s,n),v)
    m=mm([[e*2**f for e,f in zip(row,b)] for row in au],tr(dv))
    exps=weighted_smith(m,[-x for x in z for _ in range(n)],[-x for x in w for _ in range(n)])
    central=derivative(b,exps,sorted(q,reverse=True))
    left,right=gap_slope(au,q,z),gap_slope(dv,q,w)
    assert left==support_slope(au,q,z) and right==support_slope(dv,q,w)
    assert central==left+right
    l=leaf(a,t,p,z)
    d=leaf(c,s,r,w)
    return l+left,d+right


def split_edge():
    # Independent arbitrary incident directions on a square pairing.
    # This includes non-adapted bases on both sides of the edge.
    rng=Random(5501)
    count=0
    for b in ([0,0],[0,2],[0,0,2,2],[0,2,2,4],[0,0,0,0]):
        n=len(b)
        for _ in range(40):
            a,c=[change((1,)*n,rng) for _ in range(2)]
            m=mm([[e*2**f for e,f in zip(row,b)] for row in a],tr(c))
            z,w=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(2)]
            both=weighted_smith(m,z,w)
            left=weighted_smith(m,z,[0]*n)
            right=weighted_smith(m,[0]*n,w)
            for k in range(1,n+1):
                if k==n or b[k-1]!=b[k]:
                    assert sum(both[:k])+N*sum(b[:k])==sum(left[:k])+sum(right[:k])
            for length in (1,2):
                q=masses(b,length)
                assert derivative(b,both,q)==derivative(b,left,q)+derivative(b,right,q)
            count+=1
    print(count,'two-ended pairing tests passed at every strict gap and at full rank.')
    # The largest tied singular number alone need not split.
    ident=[[1,0],[0,1]]
    both=weighted_smith(ident,[-1,0],[0,-1])
    left=weighted_smith(ident,[-1,0],[0,0])
    right=weighted_smith(ident,[0,0],[0,-1])
    assert both[0]==-1 and left[0]+right[0]==-2
    print('Identity of size two: top slope 1, sum of one-ended top slopes 2.')


def main():
    split_edge()
    rng=Random(1701)
    x,y=factor('X',lengths),factor('Y',lengths)
    for name,obj in [('X',x),('Y',y),('XX',pair(x,x)),('XY',pair(x,y))]:
        a,u,b,v,c=obj
        zero=0
        for _ in range(100):
            t,s=[change(masses(vec,1),rng) for vec in (a,c)]
            z,w=[[rng.randrange(-3,4) for _ in a] for _ in range(2)]
            L,R=one(obj,t,s,z,w)
            assert L>=0 and R>=0
            zero += L+R==0
        print(name,'100 exact Smith derivatives agree with gap ranks and support optima,',zero,'flat.')
    ident=[[1,0],[0,1]]
    L,R=one(factor('bad',lengths),ident,ident,[0,1],[0,0])
    assert L+R==Q(-3,10)
    print('Negative control derivative divided by 2 log(2):',L+R)


if __name__=='__main__':
    main()
