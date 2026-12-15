"""Automatic forest choice for exact distances. Arbitrary graph, no advice."""
from collections import deque

from branch_forest import Work, divide, forest, initial, shortest, sweep


def choose(n, edges, u):
    # Begin with a best improving incoming arc at each violated head.
    ids = [[] for _ in range(n)]
    best = list(u)
    parent = [None]*n
    for i, (x, y, w) in enumerate(edges):
        ids[x].append(i)
        if u[x]+w < best[y]:
            parent[y], best[y] = i, u[x]+w
    q = deque(y for y, i in enumerate(parent) if i is not None)
    used = [i is not None for i in parent]
    for i in parent:
        if i is not None:
            x = edges[i][0]
            if not used[x]:
                used[x] = True
                q.append(x)
    # Take the best improving parent from a whole BFS level at once.
    level = [0 if a else None for a in used]
    while q:
        x = q.popleft()
        for i in ids[x]:
            _, y, w = edges[i]
            t = best[x]+w
            if t < best[y] and (level[y] is None or level[y] == level[x]+1):
                parent[y], best[y] = i, t
                if level[y] is None:
                    level[y] = level[x]+1
                    q.append(y)
    links, rest = [], []
    for i, (x, y, w) in enumerate(edges):
        if parent[y] == i:
            links.append((x, y, w, None))
        else:
            rest.append((x, y, w))
    return links, rest


def solve(n, edges, seeds):
    adj = [[] for _ in range(n)]
    edges = list(edges)
    for x, y, w in edges:
        assert w >= 0
        adj[x].append((y, w))
    upper = initial(adj, seeds)
    live = [x for x in range(n) if upper[x] is not None]
    k = len(live)
    if k == 0:
        return upper, Work(1)
    index = [None]*n
    for j, v in enumerate(live):
        index[v] = j
    s = [seeds[v] for v in live]
    d = [upper[v] for v in live]
    es = [(index[x], index[y], w) for x, y, w in edges if index[x] is not None]
    links, rest = choose(k, es, d)
    tree = forest(k, links)
    for order, _ in divide(tree, range(k), [False]*k, [False]*k):
        sweep(order, d)
    if any(d[x]+w < d[y] for x, y, w in rest):
        d, stats = shortest(k, links, rest, s, upper=d, tighten=False)
    else:
        stats = Work(k.bit_length())
    for i, x in enumerate(live):
        upper[x] = d[i]
    return upper, stats
