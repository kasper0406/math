"""Small deterministic checks for the Gaussian sign calculation. Standard library only."""
from itertools import combinations_with_replacement
from math import asin, cos, isclose, pi, sin, sqrt


def gain(x):
    return asin(sqrt(x))


def optimum(n, r):
    assert 0 <= r <= n and n > 0
    if r == n:
        return 1.0, n
    return max((0.5 + (j*pi/2 + (n-j)*gain((r-j)/(n-j))) / (pi*n), j)
               for j in range(r+1))


def fourier(m, d):
    cols = [[1/sqrt(m)]*m] if d % 2 else []
    for k in range(1, d//2 + 1):
        for wave in (sin, cos):
            cols.append([sqrt(2/m)*wave(2*pi*k*i/m) for i in range(m)])
    assert len(cols) == d
    for i, x in enumerate(cols):
        for j, y in enumerate(cols):
            assert abs(sum(a*b for a, b in zip(x, y)) - int(i == j)) < 1e-12
    for i in range(m):
        assert abs(sum(c[i]**2 for c in cols) - d/m) < 1e-12


if __name__ == '__main__':
    for m in range(1, 21):
        for d in range(m):
            fourier(m, d)
    for n in range(1, 8):
        for nums in combinations_with_replacement(range(13), n):
            if sum(nums) % 12 == 0:
                value = 0.5 + sum(gain(x/12) for x in nums)/(pi*n)
                assert value <= optimum(n, sum(nums)//12)[0] + 1e-12
    score, j = optimum(1024, 135)
    assert j == 0 and isclose(score, 0.5 + gain(135/1024)/pi, abs_tol=1e-14)
    print("Small Fourier and grid checks passed.")
    print(f"N=1024, r=135, optimal j={j}, accuracy={score:.10%}")
