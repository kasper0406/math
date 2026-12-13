"""Exact rational regression tests for the two 20R constructions.

The nilpotent list is checked before thinning. No external dependencies.
"""
from fractions import Fraction as Q
from itertools import count, product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def matrix(n, f):
    return tuple(tuple(Q(f(i, j)) for j in range(n)) for i in range(n))


def eye(n):
    return matrix(n, lambda i, j: i == j)


def unit(n, a, b):
    return matrix(n, lambda i, j: i == a and j == b)


def add(A, B, k=1):
    return matrix(len(A), lambda i, j: A[i][j] + k*B[i][j])


def scale(A, k):
    return matrix(len(A), lambda i, j: k*A[i][j])


def mul(A, B):
    return matrix(len(A), lambda i, j: sum(A[i][l]*B[l][j] for l in range(len(A))))


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def det(A):
    if not A:
        return Q(1)
    return sum((-1)**j*x*det(tuple(row[:j] + row[j+1:] for row in A[1:]))
               for j, x in enumerate(A[0]) if x)


def inv(A):
    n = len(A)
    d = det(A)
    assert d
    return matrix(n, lambda i, j: (-1)**(i+j)*det(
        tuple(row[:i]+row[i+1:] for row in A[:j]+A[j+1:]))/d)


def classical(n):
    return [(unit(n, i, j), unit(n, j, k), unit(n, k, i))
            for i, j, k in product(range(n), repeat=3)]


def strassen():
    I = eye(2)
    a, b, c, d = (unit(2, i, j) for i, j in product(range(2), repeat=2))
    return [(I, I, I), (add(c, d), a, add(b, d, -1)),
            (a, add(b, d, -1), add(c, d)), (d, add(c, a, -1), add(a, b)),
            (add(a, b), d, add(c, a, -1)), (add(c, a, -1), add(a, b), d),
            (add(b, d, -1), add(c, d), a)]


def verify_tensor(n, terms):
    for i, j, k, u, v, w in product(range(n), repeat=6):
        actual = sum(A[i][v]*B[j][w]*C[k][u] for A, B, C in terms)
        assert actual == int((i, j, k) == (u, v, w))


def two_units(A, D):
    """Both summands U have invertible U and nonzero (UD)[0,0]."""
    assert D[0][0]
    I = eye(len(A))
    for k in count(1):
        H = add(A, I, -k)
        if det(H) and mul(H, D)[0][0]:
            return H, scale(I, k)


def five(A, B, C, h):
    n = len(A)
    E = unit(n, 0, 0)
    BC = mul(B, C)
    t = trace(mul(A, BC))
    a, b = (t-3*h)/BC[0][0], (t-4*h)/C[0][0]
    D = add(mul(add(A, E, -a), BC), E, -2*h)
    F = matrix(n, lambda i, j: D[j][j])
    assert trace(F) == h
    L = matrix(n, lambda i, j: D[i][j]-D[j][j] if i > j else 0)
    U = add(add(D, F, -1), L, -1)
    K = inv(BC)
    for part in (F, add(L, E, h), add(U, E, h)):
        yield mul(part, K), B, C
    yield E, add(scale(B, a), E, -b), C
    yield E, E, add(scale(C, b), E, 5*h-t)


def build(terms, h):
    n = len(terms[0][0])
    out = [row for A, B, C in terms for Z in two_units(C, eye(n))
           for Y in two_units(B, Z) for row in five(A, Y, Z, h)]
    assert len(out) == 20*len(terms)
    for X, Y, Z in out:
        D = mul(X, mul(Y, Z))
        assert trace(D) == h
        P = eye(n)
        for _ in range(n):
            P = mul(P, D)
        assert mul(P, D) == scale(P, h)
        if not h:
            assert P == scale(eye(n), 0)
    if not h:
        E = unit(n, 0, 0)
        out.append((scale(E, n**3), E, E))
    verify_tensor(n, out)
    return out


if __name__ == '__main__':
    for name, rows in [('scalar', classical(1)), ('Strassen', strassen()),
                       ('classical', classical(3))]:
        n = len(rows[0][0])
        verify_tensor(n, rows)
        h = Q(n**3, 20*len(rows))
        pos = build(rows, h)
        nil = build(rows, Q(0))
        print(f"{name}, n={n}, R={len(rows)}, uniform terms={len(pos)}, "
              f"h={h}, nilpotent terms={len(nil)-1}, coefficients={n**6}")
