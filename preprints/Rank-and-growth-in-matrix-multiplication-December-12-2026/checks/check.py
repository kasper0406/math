"""Exact finite checks for the research note. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import product, permutations

E = [tuple(int(i == j) for j in range(4)) for i in range(4)]
CLASSICAL = [(E[2*i+j], E[2*j+k], E[2*i+k]) for i,j,k in product(range(2),repeat=3)]
# The final factor here and in the output tests is transposed relative to (1).
STRASSEN = [
    ((1,0,0,1), (1,0,0,1), (1,0,0,1)),
    ((0,0,1,1), E[0], (0,0,1,-1)),
    (E[0], (0,1,0,-1), (0,1,0,1)),
    (E[3], (-1,0,1,0), (1,0,1,0)),
    ((1,1,0,0), E[3], (-1,1,0,0)),
    ((-1,0,1,0), (1,1,0,0), E[3]),
    ((0,1,0,-1), (0,0,1,1), E[0]),
]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def signed_permutations():
    for perm in permutations(range(2)):
        for signs in product([-1,1], repeat=2):
            yield tuple(signs[i] * int(perm[i] == j)
                        for i,j in product(range(2), repeat=2))


def scales(p):
    u = Q(1,2**((p+3)//2))
    h = Q(1,2**p)
    assert (u/h).denominator == 1 and Q(1,8) <= u*u/h <= Q(1,4)
    return 1, 1+u


def variance(w,p):
    """Variance from the two actual binary endpoints, with unbounded exponents."""
    if w == 0:
        return Q(0)
    w = abs(Q(w))
    e = w.numerator.bit_length() - w.denominator.bit_length()
    if Q(2)**e > w:
        e -= 1
    step = Q(2)**(e-p)
    left = (w//step)*step
    assert left <= w < left+step
    return (w-left)*(left+step-w)


def check_grid():
    count = crossings = 0
    for p in (2,3,4,5,6,7,8,11,24,52):
        h = Q(1,2**p)
        for k in range(129):
            w = 1+Q(k,129)
            terms = [variance(w*x*y,p)/(x*y)**2
                     for x,y in product(scales(p), repeat=2)]
            assert sum(terms)/4 >= h*h*w*w/1024
            crossings += w*scales(p)[1]**2 >= 2
            count += 1
    assert crossings > 0
    print(count, "mantissa tests,", crossings, "crossings")


def check_algorithm(terms,phi,L):
    # Check all entries of the rearranged identity, including off-support zeros.
    for i,j,k,x,y,z in product(range(2), repeat=6):
        actual = sum(a[2*i+y]*b[2*j+z]*c[2*x+k] for a,b,c in terms)
        assert actual == int((i,j,k) == (x,y,z))
    assert phi == sum(dot(a,a)*dot(b,b)*dot(c,c) for a,b,c in terms)
    norm1 = lambda v: sum(map(abs,v))
    assert L == sum(norm1(a)*norm1(b)*norm1(c) for a,b,c in terms)
    assert len(terms)*min(phi,L) >= 64
    for p in (2,3,5,8,23):
        relative = Q(0)
        pairs = list(product(signed_permutations(), repeat=2))
        for U,V in pairs:
            for x,y in product(scales(p), repeat=2):
                out = [sum(U[2*i+j]*V[2*j+k] for j in range(2))
                       for i,k in product(range(2),repeat=2)]
                assert dot(out,out) == 2
                mse = sum(variance(x*y*dot(a,U)*dot(b,V),p)*dot(c,c)
                          for a,b,c in terms)
                relative += mse/(2*(x*y)**2)
        relative /= 4*len(pairs)
        h = Q(1,2**p)
        assert relative >= h*h*phi/(1024*8) >= h*h*8/(1024*len(terms))
        if terms == CLASSICAL:
            assert relative <= h*h/4
    print("R =",len(terms),"Phi =",phi,"L =",L,"passed")


def check_relaxation():
    m = 2
    n = m**4
    R = (n//m)**3
    assert R**4 == n**9 and R*m**3 == n**3
    # Enumerate each active term by fixing the class labels forced by
    # the first two factors, then check the third.
    def coeff(i,j,j2,k,i2,k2):
        return int(j//m == j2//m and i//m == i2//m and k//m == k2//m)
    for i,j,k in product(range(n),repeat=3):
        assert coeff(i,j,j,k,i,k) == 1
    assert coeff(0,0,1,0,0,0) == 1
    assert coeff(0,0,2,0,0,0) == 0
    print("Block relaxation has the intended spurious match.")


if __name__ == "__main__":
    check_grid()
    check_algorithm(CLASSICAL,8,8)
    check_algorithm(STRASSEN,32,32)
    check_relaxation()
