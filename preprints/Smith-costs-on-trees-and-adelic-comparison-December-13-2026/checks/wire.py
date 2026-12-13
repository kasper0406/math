"""Section 6. Unit edges, lambda=3 and exact diagonal valuation splits."""
from fractions import Fraction
from itertools import product
from math import prod


def minimum(p, ramification):
    # A valuation of k/e on the second diagonal gives |s|^3 = p^(-3k/e).
    # Sample both signs. The manuscript proves the bounds for all factors.
    e = ramification
    assert 3 % e == 0
    return min(
        prod(1 + Fraction(p) ** (-(3 // e) * k) for k in ks)
        for ks in product(range(-e, 2 * e + 1), repeat=3) if sum(ks) == e
    )


for prime in (2, 3, 5):
    ground, extended = (minimum(prime, e) for e in (1, 3))
    assert ground == 4 * (1 + Fraction(1, prime**3))
    assert extended == (1 + Fraction(1, prime)) ** 3
    assert ground > extended
    print(prime, "ground", ground, "ramified", extended, "ratio", ground / extended)
