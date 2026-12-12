"""Small exact checks for integer-followup.md. Run with python3."""
from itertools import product
from math import prod


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    bt = transpose(b)
    assert len(a[0]) == len(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def kron(a, b):
    return [[x*y for x in row for y in subrow] for row in a for subrow in b]


def diagonal(n, scale=1):
    return [[scale * int(i == j) for j in range(n)] for i in range(n)]


def det(a):
    """Fraction-free elimination, with row pivoting."""
    a = [row[:] for row in a]
    n = len(a)
    sign, previous = 1, 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        for j in range(i+1, n):
            for h in range(i+1, n):
                num = a[i][i]*a[j][h] - a[j][i]*a[i][h]
                a[j][h], rem = divmod(num, previous)
                assert rem == 0
        previous = a[i][i]
    return sign*a[-1][-1]


def transformed_tensor(u, a, b, c):
    au = mul(a, u)
    n = len(b)
    return [[[sum(x[j]*y[j]*z[j] for j in range(n)) for z in c]
             for y in b] for x in au]


def volumes(u, s, scales):
    r, n = len(u), len(u[0])
    maps = []
    for d, h in zip((r, n, n), scales):
        g = diagonal(d)
        g[0][0] = h
        if h != 1:
            g[0][-1] = -1  # Mix distinct grouped indices
            g[-1][0] = h
            g[-1][-1] = 0
        assert det(g) == h
        maps.append(g)
    tensor = transformed_tensor(u, *maps)
    # delta^2 = (h_A^(N/r) h_B h_C)^(2/N). Clear fractional exponents.
    delta_n = scales[0]**(n//r) * scales[1] * scales[2]
    dims = (r, n, n)
    for leg, d in enumerate(dims):
        mat = [[] for _ in range(d)]
        for idx in product(*(range(size) for size in dims)):
            i, j, k = idx
            mat[idx[leg]].append(tensor[i][j][k])
        squared = det(mul(mat, transpose(mat)))
        lower = (n*s//d)**(d*n) * delta_n**(2*d)
        assert squared**n >= lower
        if scales == (1, 1, 1):
            assert squared**n == lower


def check(ms):
    u = [[1]]
    for m in ms:
        frame = [[1, 1, m, -m], [m, -m, 1, 1]]
        if m % 2:
            doubled = mul([[1, 1], [1, -1]], frame)
            assert all(x % 2 == 0 for row in doubled for x in row)
            frame = [[x//2 for x in row] for row in doubled]
        u = kron(u, frame)
    n, r = 4**len(ms), 2**len(ms)
    s = prod((1+m*m)//(1+m%2) for m in ms)
    assert mul(u, transpose(u)) == diagonal(r, n*s//r)
    assert all(sum(x*x for x in col) == s for col in transpose(u))
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        choices = [((0, 1), (2, 3)) if (2*m//(1+m%2)) % p else ((0, 2), (1, 3))
                   for m in ms]
        covered = []
        for pairs in product(*choices):
            basis = [sum(x*4**h for h, x in enumerate(reversed(idx)))
                     for idx in product(*pairs)]
            covered.extend(basis)
            assert det([[row[j] for j in basis] for row in u]) % p
        assert sorted(covered) == list(range(n))
    if n <= 16:
        for scales in ((1, 1, 1), (2, 3, 5)):
            volumes(u, s, scales)
    print("passed", ms, "dimensions", (r, n, n), "minimum Gamma^2", n*n*s)


if __name__ == "__main__":
    for parameters in [(1,), (2,), (3,), (6,), (3, 5), (4, 6), (6, 6),
                       (2, 4, 6), (3, 4, 5)]:
        check(parameters)
    for k in range(1, 10):
        assert 37**k > 2**k * (4**k)**2
        assert 17**k < 2**k * (4**k)**2
    print("all exact checks passed")
