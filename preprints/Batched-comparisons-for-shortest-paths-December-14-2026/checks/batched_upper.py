"""Small instances of the bounded-treewidth contraction algorithm.
Each minimum over enumerated path sums denotes simultaneous pair comparisons.
The Python runner checks values and structure, not parallel speed.
"""
from collections import defaultdict
from random import Random

from batched_check import dijkstra


def paths(edges, starts):
    """Enumerate simple paths. Arcs are listed structurally before any comparison."""
    out = defaultdict(list)
    for (u, v), w in edges:
        out[u].append((v, w))
    groups = defaultdict(list)

    def visit(s, u, length, seen):
        groups[s, u].append(length)
        for v, w in out[u]:
            if v not in seen:
                visit(s, v, length+w, seen | {v})

    for s in starts:
        visit(s, s, 0, {s})
    return groups


def prescribe(nodes, kids, k):
    """Child indices exceed parent indices. Retain the root and all needed LCAs."""
    marked = set()
    residual = {}
    occupied = {}
    threshold = 0
    for v in reversed(nodes):
        size = 1 + sum(residual[u] for u in kids[v])
        below = sum(occupied[u] for u in kids[v])
        if size >= k or below == 2 or v == nodes[0]:
            marked.add(v)
            threshold += int(size >= k)
            residual[v] = 0
        else:
            residual[v] = size
        occupied[v] = bool(below or v in marked)
    assert threshold*k <= len(nodes) and len(marked) <= 2*threshold + 1
    return marked


def put(edges, pair, w):
    if pair[0] != pair[1]:
        edges[pair] = min(w, edges.get(pair, w))


def solve(bags, kids, local, link, k, fixed=False):
    """Compute distances from vertex zero, included in all bags."""
    nodes = sorted(bags)
    if len(nodes) <= k:
        flat = [e for table in [*local.values(), *link.values()] for e in table.items()]
        return {v: min(vs) for (_, v), vs in paths(flat, {0}).items()}, 1
    marked = prescribe(nodes, kids, k)
    newkids = {u: [] for u in marked}
    offers = {u: defaultdict(list) for u in marked}
    for u in marked:
        for pair, w in local[u].items():
            offers[u][pair].append(w)
    newlink = {}
    restore = []
    for u in marked:
        for v in kids[u]:
            pending, boundary, part, first, count = [v], bags[u], [], [], 0
            while pending:
                x = pending.pop()
                part.extend(link[x].items())
                if x in marked:
                    first.append(x)
                    boundary = boundary | bags[x]
                    continue
                count += 1
                part.extend(local[x].items())
                pending.extend(kids[x])
            assert len(first) <= 1 and count < k
            if first:
                target = first[0]
                newkids[u].append(target)
                newlink[target] = {}
            candidates = paths(part, boundary)
            restore.append((boundary, {pair: min(vs) for pair, vs in candidates.items()}))
            for pair, values in candidates.items():
                if pair[1] in boundary and pair[0] != pair[1]:
                    if first:
                        newlink[target][pair] = min(values)
                    else:
                        offers[u][pair].extend(values)
    newlocal = {u: {pair: min(vs) for pair, vs in entries.items()}
                for u, entries in offers.items()}
    assert len(marked) < len(nodes)
    small, depth = solve({u: bags[u] for u in marked}, newkids, newlocal, newlink,
                         k if fixed else k+1, fixed)
    ans = small.copy()
    for boundary, mins in restore:
        for (u, v), w in mins.items():
            if u in small and v not in boundary:
                ans[v] = min(ans.get(v, small[u]+w), small[u]+w)
    return ans, depth+2


def check():
    rng = Random(44471)
    jobs = rounds = 0
    for n in (1, 4, 9, 21, 35, 83):
        for shape in ('chain', 'heap', 'irregular'):
            for undirected in (False, True):
                for _ in range(10):
                    kids = {v: [] for v in range(n)}
                    bags = {0: {0, 1, 2}}
                    link = {}
                    for u in range(1, n):
                        options = [v for v in range(u) if len(kids[v]) < 2]
                        v = {'chain': u-1, 'heap': (u-1)//2, 'irregular': rng.choice(options)}[shape]
                        kids[v].append(u)
                        bags[u] = {0, u+2, rng.choice(sorted(bags[v] - {0}))}
                        link[u] = {}
                    all_edges = {}
                    local = {u: {} for u in range(n)}
                    for u in range(n):
                        for v in sorted(bags[u]):
                            for w in sorted(bags[u]):
                                if v != w and rng.randrange(3) == 0:
                                    cost = rng.randrange(5)
                                    for t in (local[u], all_edges):
                                        put(t, (v, w), cost)
                                        if undirected:
                                            put(t, (w, v), cost)
                    ref = dijkstra(range(n+2), all_edges, 0)
                    for fixed in (True, False):
                        result, depth = solve(bags, kids, local, link, 3, fixed)
                        assert result == ref, (n, shape, undirected, result, ref)
                        jobs += 1
                        rounds = max(rounds, depth)
    return jobs, rounds


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    jobs, rounds = check()
    print(f"Bag contraction: {jobs} all-label comparisons with Dijkstra, max {rounds} modeled rounds")
