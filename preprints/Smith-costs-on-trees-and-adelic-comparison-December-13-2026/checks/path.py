"""Small exact checks for the finite-place path, Python 3.11+ standard library."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import prod
from random import Random


def tr(u):
    return [list(row) for row in zip(*u)]


def mm(u, v):
    assert len(u[0]) == len(v)
    return [[sum(a*b for a, b in zip(row, col)) for col in tr(v)] for row in u]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def vp(x, p):
    assert x
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def smith(m, p, left=None, right=None):
    """Finite exponents of diag(p^left) m diag(p^right), over Q_p.

    Eliminate a pivot of minimum valuation, so row/column clearing is
    integral. Carry the scalar multiplying the current Schur complement
    separately. Negative offsets are allowed.
    """
    left = left or [0]*len(m)
    right = right or [0]*len(m[0])
    assert len(m) == len(left) and len(m[0]) == len(right)
    offset = min(left) + min(right)
    a = [[x * p**(r+c-offset) for x, c in zip(row, right)] for row, r in zip(m, left)]
    exps = []
    while a and a[0]:
        best = min(((vp(x,p),i,j) for i,row in enumerate(a)
                    for j,x in enumerate(row) if x), default=None)
        if best is None:
            break
        val,i,j = best
        exps.append(offset + val)
        offset -= val
        pivot = a[i][j]
        a = [[pivot*x - row[j]*a[i][k] for k,x in enumerate(row) if k != j]
             for h,row in enumerate(a) if h != i]
    assert sorted(exps) == exps
    return exps


def minors(m, p):
    """Independent small-matrix check via least valuations of minors."""
    exps, old = [], 0
    for k in range(1, min(len(m),len(m[0]))+1):
        determinants = []
        for rows in combinations(range(len(m)),k):
            for cols in combinations(range(len(m[0])),k):
                d = 0
                for perm in permutations(cols):
                    parity = sum(x>y for x,y in combinations(perm,2))
                    d += (-1)**parity * prod(m[i][j] for i,j in zip(rows,perm))
                if d:
                    determinants.append(vp(d,p))
        if not determinants:
            break
        new = min(determinants)
        exps.append(new-old)
        old = new
    return exps


def cost(exps, p, length):
    """Schatten cost raised to lambda=2. Only lengths 1 and 2 are used."""
    assert length in (1, 2)
    return sum(Q(p)**(-s*(2//length)) for s in exps)**length


# Columns indexed by the middle bond, rows by (active leaf, passive site).
U = [[1,0],[0,1],[0,1],[0,0]]
V = [[1,0],[0,1],[0,0],[1,0]]


def factor(kind, lengths):
    a,b,_ = lengths
    if kind == 'X':
        return [0,a], U, [0,b], V, [0,0]
    if kind == 'Y':
        return [0,0], V, [0,2*b], V, [0,0]
    if kind == 'bad':
        return [0,0], U, [0,b], V, [0,0]
    raise ValueError(kind)


def plus(x,y):
    return [a+b for a in x for b in y]


def grouped(u,v):
    # Rows (a,a',b,b'), columns (m,m'), each original index binary.
    return [[u[2*i+k][s]*v[2*j+l][t] for s,t in product(range(2),repeat=2)]
            for i,j,k,l in product(range(2),repeat=4)]


def pair(x,y):
    a,u,b,v,c = x
    d,w,e,z,f = y
    return plus(a,d),grouped(u,w),plus(b,e),grouped(v,z),plus(c,f)


def pressure(x,p,lengths):
    return prod(cost(exps,p,w) for exps,w in zip(x[::2],lengths))


def kron_with_identity(u,n):
    return [[u[i][j]*int(k==l) for j,l in product(range(len(u)),range(n))]
            for i,k in product(range(len(u)),range(n))]


def gauge(rng,n,p):
    # Exact inverse bookkeeping for arbitrary integer shears between labels.
    m,inv = eye(n),eye(n)
    for _ in range(2*n):
        i,j = rng.sample(range(n),2)
        q = rng.choice((1,-1,p,-p))
        m[i] = [x+q*y for x,y in zip(m[i],m[j])]
        for row in inv:
            row[j] -= q*row[i]
    assert mm(m,inv)==eye(n)
    return m,inv,[rng.choice((-2,-1,0,1,2)) for _ in range(n)]


def neutral(n):
    return eye(n),eye(n),[0]*n


def trial(x,p,lengths,ga,gd,gm):
    """Exact leaf costs, optimized middle, then explicit middle competitor."""
    a,u,b,v,d = x
    l,m,r = lengths
    n = len(a)
    k = len(u)//n
    t,it,h = ga
    s,is_,j = gd
    w,iw,f = gm
    leaves = cost(smith(t,p,a,h),p,l)*cost(smith(s,p,d,j),p,r)
    left = mm(kron_with_identity(it,k),u)
    right = mm(kron_with_identity(is_,k),[[z*p**y for z,y in zip(row,b)] for row in v])
    # Negative offsets multiply the rows of left and right.
    dh = [-z for z in h for _ in range(k)]
    dj = [-z for z in j for _ in range(k)]
    y = mm(left,tr(right))
    exps = smith(y,p,dh,dj)
    assert len(exps) == len(b)
    compressed = leaves*cost(exps,p,m)
    # Root B stores left, middle child C stores right. A change of basis on
    # their bond must cancel before the scalar norms are taken.
    root,child = mm(left,w),mm(right,tr(iw))
    assert mm(root,tr(child)) == y
    rootexp = smith(root,p,dh,f)[0]
    childexp = smith(child,p,dj,[-z for z in f])
    explicit = leaves*Q(p)**(-2*rootexp)*cost(childexp,p,m)
    assert explicit >= compressed
    return compressed, explicit


def gauge_checks():
    rng = Random(20261213)
    matrix_count = interior = joints = 0
    for p in (2,3,5):
        for r,c in ((3,4),(4,3),(4,4)):
            for _ in range(20):
                m = [[rng.randrange(-5,6)*p**rng.randrange(4) for _ in range(c)]
                     for _ in range(r)]
                assert smith(m,p)==minors(m,p)
                matrix_count += 1
        for lengths in ((1,2,1),(2,1,2),(1,1,2)):
            x,y = factor('X',lengths),factor('Y',lengths)
            for w in (x,y,pair(x,x),pair(x,y)):
                target = pressure(w,p,lengths)
                n = len(w[0])
                z = neutral(n)
                assert trial(w,p,lengths,z,z,z) == (target,target)
                if n == 4:
                    partner = x if w==pair(x,x) else y
                    assert target == pressure(x,p,lengths)*pressure(partner,p,lengths)
                for _ in range(24):
                    g = gauge(rng,n,p)
                    assert trial(w,p,lengths,z,z,g)[0] == target
                    interior += 1
                    h,k = gauge(rng,n,p),gauge(rng,n,p)
                    assert trial(w,p,lengths,h,k,g)[0] >= target
                    joints += 1
    lengths = (1,2,1)
    w = factor('bad',lengths)
    h = eye(2),eye(2),[0,1]
    best,_ = trial(w,2,lengths,h,neutral(2),neutral(2))
    ratio = best/pressure(w,2,lengths)
    assert ratio == Q(9,10)
    print(matrix_count,'Smith spectra matched independent minor calculations.')
    print(interior,'middle gauges and',joints,'joint gauges checked over 2, 3 and 5.')
    print('Negative control improved the unbalanced exp(price) by a factor',ratio)


if __name__ == '__main__':
    gauge_checks()
