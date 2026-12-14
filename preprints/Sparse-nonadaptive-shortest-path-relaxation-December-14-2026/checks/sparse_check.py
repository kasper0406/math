"""Small independent sanity checks. These do not simulate the huge asymptotic graph."""
from itertools import permutations, product
from random import Random


def trial(path, schedule, n):
    length = len(path) - 1
    expensive = length + 2
    cheap = list(zip(path, path[1:]))
    labels = [expensive] * n
    labels[path[0]] = 1
    matched = 0
    for arc in schedule:
        x, y = arc
        w = 1 if arc in cheap else expensive
        labels[y] = min(labels[y], labels[x] + w)
        if matched < length and arc == cheap[matched]:
            matched += 1
        assert (labels[path[-1]] == length + 1) == (matched == length)
        assert all(labels[x] == (j + 1 if j <= matched else expensive)
                   for j, x in enumerate(path))


def color(block):
    remaining = set(block)
    red, blue = set(), set()
    while remaining:
        vertices = {z for arc in remaining for z in arc}
        degree = {z: sum(z in e for e in remaining) for z in vertices}
        x = min(vertices, key=degree.get)
        assert degree[x] <= 4
        red.update(e for e in remaining if e[0] == x)
        blue.update(e for e in remaining if e[1] == x)
        remaining = {e for e in remaining if x not in e}
    assert red | blue == set(block) and red.isdisjoint(blue)
    return red, blue


def prices(rng):
    # Every block is a subgraph of a 2-out graph. Hence every subset spans <=2|S|.
    n, d = 8, 131072
    graph = [(u, v) for u in range(n)
             for v in rng.sample([x for x in range(n) if x != u], 2)]
    blocks = [color(rng.sample(graph, rng.randrange(8, 17))) for _ in range(5)]
    # Count walks by dynamic programming, in both directions.
    paths = [1] * n
    fw = [1] * n
    bw = [1] * n
    for red, blue in blocks:
        new, nf = [0] * n, [0] * n
        for u, v in red | blue:
            new[v] += paths[u]
            nf[v] += fw[u] * (65536 if (u, v) in red else 1)
        paths, fw = new, nf
    for red, blue in reversed(blocks):
        nb = [0] * n
        for u, v in red | blue:
            nb[u] += bw[v] * (65536 if (u, v) in blue else 1)
        bw = nb
    assert 2 * sum(paths) * 256**5 <= sum(fw) + sum(bw)
    assert max(sum(fw), sum(bw)) <= n * (4 * d)**5


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    edges = list(permutations(range(3), 2))
    checks = 0
    for order in permutations(range(3)):
        for schedule in product(edges, repeat=5):
            trial(order, schedule, 3)
            checks += 1
    rng = Random(23118)
    edges = list(permutations(range(10), 2))
    for _ in range(500):
        trial(rng.sample(range(10), 7), rng.choices(edges, k=120), 10)
        prices(rng)
    print(f"Sparse schedules: {checks} exhaustive tests, 500 longer tests, 500 block price checks")


if __name__ == "__main__":
    main()
