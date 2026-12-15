"""Queue primitives for clocks.py. All handles are dense integer IDs."""
from bisect import bisect_left


class _Node:
    def __init__(self, keys, children, where):
        self.parent = None
        self.keys, self.children = keys, children
        for c in children:
            c.parent = self
        for k in keys:
            where[k] = self


class Levels:
    """(2,4)-tree with actual keys at internal nodes.

    Adjacent predecessor and successor are supplied for every change. If
    one endpoint is internal, its in-order neighbor in that gap is a leaf
    key. No search from the root is needed except for predecessor().
    """
    def __init__(self, size):
        self.root = None
        self.where = [None]*size
        self.splits = self.fusions = 0

    def predecessor(self, k):
        a = self.root
        best = -1
        while a is not None:
            i = bisect_left(a.keys, k)
            if i:
                best = a.keys[i-1]
            a = a.children[i] if a.children else None
        return best

    def add(self, k, previous, following):
        assert self.where[k] is None
        if self.root is None:
            self.root = _Node([k], [], self.where)
            return
        a = self.where[previous] if previous >= 0 else None
        if a is None or a.children:
            assert following >= 0
            a = self.where[following]
        assert not a.children
        a.keys.insert(bisect_left(a.keys, k), k)
        self.where[k] = a
        while len(a.keys) == 4:
            self.splits += 1
            up = a.parent
            middle = a.keys[1]
            right = _Node(a.keys[2:], a.children[2:], self.where)
            a.keys, a.children = a.keys[:1], a.children[:2]
            if up is None:
                self.root = _Node([middle], [a, right], self.where)
                break
            j = up.children.index(a)
            up.keys.insert(j, middle)
            self.where[middle] = up
            up.children.insert(j+1, right)
            right.parent = up
            a = up

    def remove(self, k, following):
        a = self.where[k]
        self.where[k] = None
        if a.children:
            assert following >= 0
            leaf = self.where[following]
            assert not leaf.children
            a.keys[a.keys.index(k)] = following
            self.where[following] = a
            leaf.keys.remove(following)
            a = leaf
        else:
            a.keys.remove(k)
        while not a.keys:
            up = a.parent
            if up is None:
                self.root = a.children[0] if a.children else None
                if self.root:
                    self.root.parent = None
                break
            j = up.children.index(a)
            left = j > 0
            sibling = up.children[j-1 if left else j+1]
            p = j-1 if left else j
            pivot = up.keys[p]
            self.where[pivot] = a
            a.keys.append(pivot)
            if len(sibling.keys) > 1:
                up.keys[p] = sibling.keys.pop(-1 if left else 0)
                self.where[up.keys[p]] = up
                if sibling.children:
                    c = sibling.children.pop(-1 if left else 0)
                    c.parent = a
                    a.children.insert(0 if left else 1, c)
                break
            self.fusions += 1
            self.where[sibling.keys[0]] = a
            a.keys.insert(0 if left else 1, sibling.keys[0])
            for c in sibling.children:
                c.parent = a
            a.children = sibling.children+a.children if left else a.children+sibling.children
            up.children.remove(sibling)
            sibling.parent = None
            up.keys.pop(p)
            a = up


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
