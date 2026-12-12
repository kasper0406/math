"""Small exact checks for transitions.md. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import product


def profile(v):
    """exp(R/b) at equal arms b for a binary four-term example, v=z^(m/2)."""
    return (1 + v)**3 / v if v >= Q(1, 2) else Q(27, 4)


def check_binary():
    # m = val(4c). The normalized variable here is t = sqrt(z).
    cases = 0
    for m in (1, 2, 3, 5):
        for t in (Q(1, 5), Q(1, 2), Q(2, 3), Q(9, 10), Q(1)):
            v = t ** m
            y = max(Q(1, 3), v / (1 + v))
            r = (3*y - 1)/2
            assert 0 <= r <= Q(1, 4)
            assert 3*(y-r)+r == 1
            # The derivative in y has the sign of v(1-y)-y.
            residual = v*(1-y)-y
            assert residual <= 0 and r*residual == 0
            assert (profile(v) == Q(27, 4)) == (4*(t*t)**m <= 1)
            if r:
                assert profile(v) == 1/(y*(1-y)**2)
                # minus d log(profile) / d(-log z) equals m r
                dv = (1+v)**2*(2*v-1)/v**2
                assert Q(m, 2)*v*dv/profile(v) == m*r
            cases += 1
    # Match the two analytic formulas through first order but not second.
    v = Q(1, 2)
    assert (1+v)**3/v == Q(27, 4)
    assert 2*v+3-1/v**2 == 0
    assert 2+2/v**3 == 18
    print(cases, "binary cases and the C1, non-C2 join passed")


def check_two_thresholds():
    # Two labelled blocks with v=z and v=z^2. The join positions are
    # 2z=1 and 2z^2=1. Testing z=u^3 makes both active cube roots rational.
    regimes = set()
    for z in (Q(1, 4), Q(1, 2), Q(3, 5), Q(3, 4), Q(1)):
        regimes.add((2*z > 1, 2*z*z > 1))
    assert regimes == {(False, False), (True, False), (True, True)}
    for u in (Q(9, 10), Q(10, 11), Q(1)):
        z = u**3
        f, g = profile(z), profile(z*z)
        a, b = (1+z)/u, (1+z*z)/(u*u)
        assert f == a**3 and g == b**3
        X = (a+b)**3
        assert (X-f-g)**3 == 27*f*g*X
    x = 8*Q(27, 4)
    assert (x-2*Q(27, 4))**3 == 27*Q(27, 4)**2*x
    print("three direct-sum regimes and algebraic relation passed")


def check_wires():
    # Equal arms b give distance 2b. With valuations m_j, exp(R/b)
    # equals (sum_j t^m_j)^2 for t=sqrt(z).
    for t in (Q(1, 5), Q(1, 2), Q(9, 10), Q(1)):
        def price(ms):
            return sum(t**m for m in ms)**2
        for a, b in product(((0, 1), (0, 0, 2), (0, 2, 3)), repeat=2):
            assert price([i+j for i in a for j in b]) == price(a)*price(b)
    print("36 wire profile products passed")


if __name__ == "__main__":
    check_binary()
    check_two_thresholds()
    check_wires()
