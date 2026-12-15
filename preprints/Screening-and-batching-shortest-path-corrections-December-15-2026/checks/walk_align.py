"""Extract and join edge-disjoint cycles."""


def circuits(n, edges):
    """Delete cycles on the active path. Join overlapping cycles by Hierholzer."""
    todo = [[] for _ in range(n)]
    chosen = [[] for _ in range(n)]
    for x, y, _ in edges:
        if x != y:
            todo[x].append(y)
    pos = [-1]*n
    stack = []
    order = []
    for r in range(n):
        if pos[r] == -2:
            continue
        assert pos[r] == -1
        stack.append(r)
        pos[r] = 0
        while stack:
            x = stack[-1]
            if not todo[x]:
                pos[x] = -2
                order.append(stack.pop())
                continue
            y = todo[x].pop()
            if pos[y] == -1:
                pos[y] = len(stack)
                stack.append(y)
            elif pos[y] >= 0:
                chosen[x].append(y)
                while stack[-1] != y:
                    v = stack.pop()
                    pos[v] = -1
                    chosen[stack[-1]].append(v)
    walks = []
    for r in range(n):
        if chosen[r]:
            stack.append(r)
            tail = []
            while stack:
                x = stack[-1]
                if chosen[x]:
                    stack.append(chosen[x].pop())
                else:
                    tail.append(stack.pop())
            assert tail[0] == tail[-1] == r
            walks.append(tail[:0:-1])
    return walks, order[::-1]
