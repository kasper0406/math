"""Regression tests for the complex conjugations in the proof note.

Inputs have small Gaussian integer entries. No divisions or normalizations.
Python 3.10+ without external packages. Keep assertions enabled.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def eye(n):
    return matrix(n, lambda i, j: i == j)


def unit(n, a, b):
    return matrix(n, lambda i, j: i == a and j == b)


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


def matrix(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def add(A, B, k=1):
    return matrix(len(A), lambda i, j: A[i][j] + k*B[i][j])


def mul(A, B):
    n = len(A)
    return matrix(n, lambda i, j: sum(A[i][k]*B[k][j] for k in range(n)))


def adj(A):
    return matrix(len(A), lambda i, j: A[j][i].conjugate())


def kron(A, B):
    n = len(B)
    return matrix(n*len(A), lambda i, j: A[i//n][j//n] * B[i%n][j%n])


def summation(n, terms):
    out = matrix(n, lambda i, j: 0)
    for T in terms:
        out = add(out, T)
    return out


def contraction():
    # Unimodular shear on each wire, with its exact inverse.
    units = [unit(2, 0, 1), unit(2, 1, 0), unit(2, 0, 1)]
    values = (1j, 1+1j, 1-1j)
    G = [add(eye(2), E, z) for E, z in zip(units, values)]
    inv = [add(eye(2), E, -z) for E, z in zip(units, values)]
    formulas = [tuple(mul(mul(G[k], row[k]), inv[(k+1) % 3]) for k in range(3))
                for row in strassen()]
    # Negative control. Conjugating one of the inputs changes the tensor.
    altered = [(A, tuple(zip(*adj(B))), C) for A, B, C in formulas]
    try:
        verify_tensor(2, altered)
    except AssertionError:
        pass
    else:
        raise AssertionError("Failed to detect a conjugated input")
    for _ in range(3):
        verify_tensor(2, formulas)
        for i, j, k, l in product(range(2), repeat=4):
            value = sum(A[i][j]*adj(mul(B, C))[k][l].conjugate()
                        for A, B, C in formulas)
            assert value == 2*int((i, j) == (k, l))
        formulas = [(B, C, A) for A, B, C in formulas]
    print("Complex Strassen shears: full tensor and 3 contractions verified")


def partial_transpose():
    n = 3
    d = n*n
    F = [matrix(n, lambda i, j: ((1+i+2*j*k) % 3-1) + 1j*((i*j+i+k) % 3-1))
         for k in range(3)]

    def transpose2(A):
        return matrix(d, lambda i, j: A[i//n*n+j%n][j//n*n+i%n])

    G = matrix(d, lambda i, j: sum(A[i//n][i%n]*A[j//n][j%n].conjugate() for A in F))
    T = transpose2(G)
    M = transpose2(mul(T, T))
    swap = matrix(d, lambda i, j: int(i%n*n+i//n == j))
    assert T == mul(summation(d, (kron(A, adj(A)) for A in F)), swap)
    assert M == summation(d, (kron(mul(A, adj(B)), tuple(zip(*mul(adj(A), B))))
                              for A, B in product(F, repeat=2)))
    assert M == adj(M)
    assert sum(M[i][i] for i in range(d)) == sum(z*z.conjugate() for row in G for z in row)

    def form(A, x):
        return sum(x[i].conjugate()*A[i][j]*x[j] for i, j in product(range(d), repeat=2))

    def norm2(x):
        return sum(z*z.conjugate() for z in x)

    vectors = list(product((0, 1, 1j), repeat=n))
    for u, v in product(vectors, repeat=2):
        x = tuple(a*b for a, b in product(u, v))
        z = tuple(a*b.conjugate() for a, b in product(u, v))
        q = form(G, z)
        assert q == form(T, x)
        bound = norm2(x)*form(M, z)
        assert q.imag == bound.imag == 0 and q.real**2 <= bound.real
    print(f"Partial transpose identities and {len(vectors)**2} product-vector inequalities verified")


if __name__ == "__main__":
    contraction()
    partial_transpose()
