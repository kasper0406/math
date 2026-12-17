"""Strict repair with one Fibonacci heap handle per vertex."""


class _Item:
    def __init__(self, v, key):
        self.v = v
        self.key = key
        self.mark = False
        self.parent = self.child = None
        self.degree = 0
        self.left = self.right = self


def _link(head, x):
    if head is None:
        return x
    x.left, x.right = head, head.right
    x.right.left = x
    head.right = x
    return head


def _detach(x):
    if x.right is x:
        return None
    other = x.right
    x.left.right = x.right
    x.right.left = x.left
    x.left = x.right = x
    return other


class FibHeap:
    """One live node per vertex. Only the costs are compared."""
    def __init__(self, n):
        self.handle = [None]*n
        self.best = None
        self.size = 0
        self.cuts = self.links = 0

    def __bool__(self):
        return self.best is not None

    def _root(self, x):
        x.parent, x.mark = None, False
        head = _link(self.best, x)
        self.best = x if x.key < head.key else head

    def offer(self, v, key):
        a = self.handle[v]
        if a is None:
            self.handle[v] = _Item(v, key)
            self._root(self.handle[v])
            self.size += 1
            return
        assert key < a.key
        a.key = key
        parent = a.parent
        if parent is not None and a.key < parent.key:
            while parent is not None:
                self.cuts += 1
                parent.child = _detach(a)
                parent.degree -= 1
                self._root(a)
                a, parent = parent, parent.parent
                if parent is not None and not a.mark:
                    a.mark = True
                    break
        if key < self.best.key:
            self.best = self.handle[v]

    def pop(self):
        z = self.best
        self.handle[z.v] = None
        slots = [None]*(2*self.size.bit_length()+2)
        self.size -= 1
        self.best = _detach(z)
        while z.child is not None:
            a = z.child
            z.child = _detach(a)
            self._root(a)
        while self.best is not None:
            a = self.best
            self.best = _detach(a)
            while slots[a.degree] is not None:
                self.links += 1
                b = slots[a.degree]
                slots[a.degree] = None
                if b.key < a.key:
                    a, b = b, a
                b.mark, b.parent = False, a
                a.child = _link(a.child, b)
                a.degree += 1
            slots[a.degree] = a
        for a in slots:
            if a is not None:
                self._root(a)
        return z.key, z.v


def repair(g, upper):
    """Dijkstra on the remaining strict improvements. Return deletion count."""
    d = list(upper)
    heap = FibHeap(len(g))
    popped = 0

    def scan(x, z):
        for y, w in g[x]:
            t = z+w
            if t < d[y]:
                d[y] = t
                heap.offer(y, t)

    for x, z in enumerate(upper):
        scan(x, z)
    while heap:
        z, x = heap.pop()
        popped += 1
        scan(x, z)
    assert popped <= len(g)
    return d, popped
