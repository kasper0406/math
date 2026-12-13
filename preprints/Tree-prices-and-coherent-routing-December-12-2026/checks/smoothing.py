"""Small checks of the smoothing supplement. Run with Python 3.11+."""
from fractions import Fraction as Q
from math import comb, exp, fsum, log


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def project(v, x):
    """Orthogonal projection away from the real vector v."""
    scale = Q(dot(v, x), dot(v, v))
    return [a-scale*b for a, b in zip(x, v, strict=True)]


def compression():
    # Keep only the singular space for the smaller singular value.
    # Near-perfect overlap there is consistent with exact cancellation.
    large = 10**6
    left, right = [1, 1000], [-1, 1000]
    assert Q(1, dot(left, left)) < Q(1, 1000)
    assert dot(left, [large*right[0], right[1]]) == 0

    # Now enforce the hypothesis on the whole high space at threshold 1.
    diagonal = [large, 1, Q(1, 2)]
    a, b = [1, 1, 100], [1, -1, 100]
    for v in (a, b):
        assert Q(dot(v[:2], v[:2]), dot(v, v)) <= Q(2, 1000)

    def transfer(x):
        z = project(b, x)
        return project(a, [d*y for d, y in zip(diagonal, z)])

    x, y = transfer([1, 0, 0]), transfer([0, 1, 0])
    # Positive definite restricted Gram minus (4/5)^2 I by Sylvester.
    u, v = dot(x, x)-Q(16, 25), dot(y, y)-Q(16, 25)
    assert u > 0 and u*v > dot(x, y)**2
    print("exact cancellation and full-threshold compression passed")


def entropy(q):
    return -fsum(p*log(p) for p in (q, 1-q) if p)


def divergence(q, p):
    return -entropy(q)-q*log(p)-(1-q)*log(1-p)


def label(p, W=3, T=4):
    # Floating cross-check against the scalar constrained type problem.
    def tilted(t):
        k = 1/(1+t*W)
        return p**k/(p**k+(1-p)**k)

    def pressure(t):
        k = 1/(1+t*W)
        return log(p**k+(1-p)**k)/k

    star = divergence(tilted(T), p)
    assert abs(star-(T*W*entropy(tilted(T))-pressure(T))) < 1e-12
    scores = []
    for r in (0.01, 0.1, 1):
        lo, hi = 0, T
        for _ in range(60):
            mid = (lo+hi)/2
            if divergence(tilted(mid), p) <= r:
                lo = mid
            else:
                hi = mid
        score = (pressure(lo)+r)/lo-r/T
        # Independently enumerate feasible binary types.
        grid = [k/20000 for k in range(20001)]
        primal = max(W*entropy(q)-divergence(q, p)/T for q in grid
                     if divergence(q, p) <= r)
        assert -1e-12 <= score-primal < 0.001
        assert (score < pressure(T)/T-1e-9) == (r < star-1e-9)
        scores.append(round(score, 6))

        # Construct a finite admissible diagonal approximant by type deletion.
        n = 80
        probabilities = [comb(n, k)*p**k*(1-p)**(n-k) for k in range(n+1)]
        keep = [k for k, mass in enumerate(probabilities)
                if mass >= exp(-n*r)/(n+1)]
        removed = fsum(v for k, v in enumerate(probabilities) if k not in keep)
        assert removed <= exp(-n*r)
        alpha = 1/(1+T*W)
        normalized = fsum(probabilities[k] for k in keep)
        moment = fsum(comb(n, k)*(p**k*(1-p)**(n-k)/normalized)**alpha
                      for k in keep)
        price = log(moment)/(T*alpha)
        # Each retained type costs <= n score + (1/lo-1/T) log(n+1)
        # before reassembly and normalization.
        bound = n*score+(1/lo+W)*log(n+1)-log(normalized)/T
        assert price <= bound+1e-10
    print("floating binary check", p, "threshold", round(star, 6), "scores", scores)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    compression()
    for p in (0.5, 0.8, 0.99):
        label(p)
