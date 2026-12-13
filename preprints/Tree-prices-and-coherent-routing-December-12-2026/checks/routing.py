"""Small exact checks for routing and coherent preparation. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, permutations


def rank(tensor, cut):
    rows = defaultdict(dict)
    for indices, value in tensor.items():
        if value:
            rows[indices[:cut]][indices[cut:]] = Q(value)
    pivots = {}
    for row in rows.values():
        while row:
            i = min(row)
            v = row[i]
            if i not in pivots:
                pivots[i] = {j: x/v for j, x in row.items()}
                break
            for j, x in pivots[i].items():
                row[j] = row.get(j, 0) - v*x
                if not row[j]:
                    del row[j]
    return len(pivots)


def gate(d):
    # Computational input and output indices, with control retained at B.
    tensor = {}
    for e in range(3):
        for x in product(range(d), repeat=4):
            y = list(x)
            y[e], y[e+1] = y[e+1], y[e]
            tensor[tuple((x[i], y[i], e if i == 1 else None) for i in range(4))] = 1
    ranks = [rank(tensor, i) for i in (1, 2, 3)]
    assert ranks == [d*d, d*d+1, d*d]
    print("gate", d, "ranks", ranks)


def probe(d):
    # Exchanged-label coordinates. Use unnormalized branch amplitudes 2,3,2
    # to test the spectral formulas at rational probabilities.
    q = d*d-1
    full = {}
    for e, v in enumerate([2, 3, 2]):
        for k in range(q+1):
            indices = tuple((k if i in (e, e+1) else 0, e if i == 1 else 0)
                            for i in range(4))
            full[indices] = v

    def count(x):
        return sum(i != 0 for i, _ in x)

    keep = {x: v for x, v in full.items() if count(x) == 2}
    assert sum(v*v for v in keep.values()) == 17*q
    for x, y in product(full, repeat=2):
        for mask in product((False, True), repeat=4):
            u = tuple(a if b else c for a, b, c in zip(x, mask, y))
            v = tuple(c if b else a for a, b, c in zip(x, mask, y))
            assert (count(u)+count(v) == 4) == (x in keep and y in keep)
    for cut in (1, 2, 3):
        # Split the coefficient matrix into connected bipartite components.
        # Each component must have rank one. Its squared norm is an eigenvalue.
        pending = set(keep)
        values = []
        while pending:
            block = {pending.pop()}
            while True:
                left = {x[:cut] for x in block}
                right = {x[cut:] for x in block}
                more = {x for x in pending if x[:cut] in left or x[cut:] in right}
                if not more:
                    break
                block |= more
                pending -= more
            assert rank({x: keep[x] for x in block}, cut) == 1
            values.append(sum(keep[x]**2 for x in block))
        expected = [4*q, 4*q]+[9]*q if cut == 2 else [13*q]+[4]*q
        assert sorted(values) == sorted(expected)
    print("probe", d, "spectra and two-copy label counts passed")


def teleport():
    # Real Pauli Bell basis in dimensions 1,2,4. The sender retains a
    # distinct orthogonal label for each dimension. All sums below are exact.
    M = 16
    for r in (1, 2, 4):
        gram = Counter()
        for t in range(M):
            a, b = divmod(t % (r*r), r)
            # Sender bras have entries sqrt(r/M) times these signs.
            bra = {(i, i ^ a): (-1)**((i & b).bit_count()) for i in range(r)}
            for x, y in product(bra, repeat=2):
                gram[x, y] += Q(r, M)*bra[x]*bra[y]
            # Combine the bra with a normalized pair and correct the receiver.
            for x in range(r):
                out = Counter()
                for z in range(r):
                    y = z ^ a
                    out[y] += Q(1, 4)*bra.get((x, z), 0)*(-1)**((y & b).bit_count())
                assert all(out[y] == Q(int(y == x), 4) for y in range(r))
        pairs = list(product(range(r), repeat=2))
        assert all(gram[x, y] == int(x == y) for x, y in product(pairs, repeat=2))
    print("common transcript, complete sender and amplitude 1/4 on every block passed")


def shapes():
    # Three copies of an asymmetric GHZ. Project each suffix onto the
    # trivial or standard representation of S3. Sign vanishes by cut rank 2.
    words = list(product(range(2), repeat=3))
    start = {(x,)*4: Q(2**sum(x)) for x in words}
    total = strict = 0
    for std in product((0, 1), repeat=3):
        state = start
        for i, use_std in enumerate(std, 1):
            projected = Counter()
            for x, val in state.items():
                if use_std:
                    projected[x] += val
                for perm in permutations(range(3)):
                    y = x[:i] + tuple(tuple(w[j] for j in perm) for w in x[i:])
                    projected[y] += (-1 if use_std else 1)*val/6
            state = {x: val for x, val in projected.items() if val}
        total += sum(v*v for v in state.values())
        if state:
            for i, k in enumerate(std, 1):
                r = rank(state, i)
                assert r > 0 and r % (1+k) == 0
                strict += r < 4  # both endpoint isotypic spaces have dimension 4
    assert total == 5**3 and strict > 0
    print("S3 sector mass, irreducible rank divisibility and strict savings passed")


def prefix():
    powers = [2**13, 1, 1]
    lengths = [1, 2, 2]
    assert sum(Q(1, 2**k) for k in lengths) == 1
    assert sum(x*2**(12*k) for x, k in zip(powers, lengths)) == 4**13
    print("binary GHZ cost attained exactly")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for d in (2, 3, 4):
        gate(d)
        probe(d)
    teleport()
    shapes()
    prefix()
