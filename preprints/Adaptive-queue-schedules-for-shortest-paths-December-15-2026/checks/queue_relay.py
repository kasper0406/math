"""Cross-check unrestricted delayed scans against the physical graph and FIFO clocks."""
from functools import lru_cache
from itertools import permutations, product
from random import Random
from queue_check import check_metric


def build(r, h, order):
    d = 2*h
    w = d+1

    def cost(i, j):
        p = order[j][i] if j < h else i
        return w*((d+2)*(r+1) + j*(r+1) + p)

    graph = [[] for _ in range(1+2*r*w)]
    truth = [0]*len(graph)
    for i in range(r):
        first = 1+2*i*w
        graph[0].append((first+d, 1))
        for j in range(w):
            x = first+j
            y = x+w
            truth[x], truth[y] = w-j, cost(i, j)
            if j:
                graph[x].append((x-1, 1))
            graph[x].append((y, cost(i, j)+j-truth[x]))
            if j < d:
                graph[y].append((y+1, cost(i, j+1)-cost(i, j)))
            else:
                graph[y].append((0, 1))
    check_metric(graph, [truth[1:]])
    assert sum(map(len, graph)) == 3*r*w
    return graph, tuple(truth)


def enumerate_graph(r, h, rank, order, mode='all'):
    graph, truth = build(r, h, order)
    d, w = 2*h, 2*h+1
    n = len(truth)
    labels = [float('inf')]*n
    labels[0] = 0
    queue = []
    for x, weight in graph[0]:
        labels[x] = weight
        queue.append(x)
    transitions = 0
    def cell(i, j):
        return 1+(2*i+1)*w+j

    @lru_cache(None)
    def visit(q, labels, gate, virtual, gaps, progress):
        nonlocal transitions
        if not q:
            assert labels == truth and not any(gate)
            return 1, 0, 0
        # The release path or the earliest unfinished position provides one
        # representative for every unfinished chain.
        reps = []
        for i in range(r):
            if gate[i] > 0:
                u = cell(i, 0)-w+gate[i]-1
                assert u in q and labels[u] == truth[u]
                reps.append(labels[u])
            elif progress[i] <= d:
                u = cell(i, progress[i])
                assert u in q and labels[u] == truth[u]
                reps.append(labels[u])
            for j in range(w):
                u = cell(i, j)
                ready = gate[i] <= j
                assert (u in q) == (ready and j in virtual[i])
                assert labels[u] == (truth[u]+gaps[i][j] if ready else float('inf'))
                if u in q and j < d and u+1 in q:
                    assert q.index(u+1) < q.index(u)
        if mode == 'all':
            choices = q
        elif mode == 'fifo':
            choices = q[:1]
        elif mode == 'min':
            choices = (min(q, key=labels.__getitem__),)
        else:
            assert mode == 'overwrite'
            choices = (min(q),)  # all relays, then positions in forward order per chain
        count, best, worst = 0, float('inf'), 0
        for v in choices:
            transitions += 1
            q1, labels1 = list(q), list(labels)
            q1.remove(v)
            changed = 0
            for y, a in graph[v]:
                if labels[v]+a < labels1[y]:
                    labels1[y] = labels[v]+a
                    if y not in q1:
                        q1.append(y)
                    changed += 1
            i, off = divmod(v-1, 2*w)
            def put(xs, x):
                return xs[:i]+(x,)+xs[i+1:]
            if off < w:
                assert off == gate[i]-1
                future = visit(tuple(q1), tuple(labels1), put(gate, off), virtual, gaps, progress)
                fee = 0
            else:
                j = off-w
                assert changed == int(j < d)
                pending = list(virtual[i])
                pending.remove(j)
                if j < d and j+1 not in pending:
                    pending.append(j+1)
                nextgap = list(gaps[i])
                if j < d:
                    assert nextgap[j] < nextgap[j+1]
                    nextgap[j+1] = nextgap[j]
                older = sum(z < labels[v] for z in reps)
                actual = sum(labels[z] < labels[v] for z in q)
                assert older <= actual
                jump = j+1 in virtual[i] and older >= rank
                if jump:
                    assert v != q[0] and actual >= rank
                fee = changed + h*jump
                future = visit(tuple(q1), tuple(labels1), gate, put(virtual, tuple(pending)),
                               put(gaps, tuple(nextgap)), put(progress, progress[i]+(progress[i]==j)))
            count += future[0]
            best = min(best, future[1]+fee)
            worst = max(worst, future[2]+fee)
        return count, best, worst

    count, best, worst = visit(tuple(queue), tuple(labels), (w,)*r,
                               (tuple(reversed(range(w))),)*r, (tuple(range(w)),)*r, (0,)*r)
    return count, visit.cache_info().currsize, transitions, best, worst


def main():
    cases = states = transitions = schedules = 0
    for r, h in [(1, 3), (2, 1)]:
        for rank in [1, 2]:
            for order in product(permutations(range(r)), repeat=h):
                n, s, t, low, high = enumerate_graph(r, h, rank, order)
                assert low == r*(2*h)
                cases += 1
                states += s
                transitions += t
                schedules += n
    print(f"Delayed release: {cases} cases, {states} states, {transitions} transitions, "
          f"{schedules} unrestricted schedules")
    rng = Random(231230)
    for r, h in [(4, 2), (5, 3), (6, 4)]:
        order = [rng.sample(range(r), r) for _ in range(h)]
        for mode in ('fifo', 'min', 'overwrite'):
            n, _, _, low, high = enumerate_graph(r, h, 1, order, mode)
            assert n == 1 and low == high
            if mode == 'fifo':
                assert low == r*h*(2*h+1)
            elif mode == 'min':
                assert low == 2*r*h
            else:
                assert low > 2*r*h
    print("Delayed release: 9 larger policy checks passed")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so test assertions are active")
    main()
