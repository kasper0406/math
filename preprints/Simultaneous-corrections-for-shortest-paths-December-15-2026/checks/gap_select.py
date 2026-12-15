"""Exact k-selection in a Fibonacci forest, for distinct live tuple keys.

Reference implementation of the soft-selection approach of Kaplan, Kozma,
Zamir and Zwick and Sandlund and Zhang. The temporary queue follows
Brodal's soft sequence heaps. For a previously announced corruption only
the count at its upper representative is needed.
"""
from collections import deque
from heapq import heapify, merge

from profile_batches import ring


def select(values, i):
    """Deterministic linear selection. Inputs to this helper are distinct."""
    while len(values) > 24:
        med = []
        for j in range(0,len(values),5):
            g = sorted(values[j:j+5])
            med.append(g[len(g)//2])
        p = select(med,len(med)//2)
        low = [x for x in values if x < p]
        if i == len(low):
            return p
        if i < len(low):
            values = low
        else:
            i -= len(low)+1
            values = [x for x in values if p < x]
    return sorted(values)[i]


class Item:
    __slots__ = ("key","row","i","waiting","count")

    def __init__(self,row,i):
        self.row,self.i,self.key = row,i,row[i][0]
        self.waiting = None
        self.count = 0

    def __lt__(self,b):
        return self.key < b.key


class Sequence:
    def __init__(self,r,row,after):
        self.r,self.row,self.after = r,row,after
        self.fix()

    def fix(self):
        other = self.after.best if self.after else None
        self.best = other if other and other.row[0] < self.row[0] else self


class Soft:
    def __init__(self):
        self.head = None
        self.inserts = self.pruned = self.announced = self.paid = 0

    def insert(self,x):
        self.inserts += 1
        row,r = deque([x]),0
        while self.head and self.head.r == r:
            row = deque(merge(self.head.row,row))
            self.head = self.head.after
            r += 1
            if r > 4 and r%2 == 0:
                # Keep both ends. Bind the removed representative and
                # its lower witnesses to the left, its debts to the right.
                keep = deque([row.popleft()])
                while len(row) >= 2:
                    mid,right = row.popleft(),row.popleft()
                    left = keep[-1]
                    left.waiting = (left.waiting,mid,mid.waiting)
                    mid.waiting = None
                    right.count += mid.count+1
                    keep.append(right)
                    self.pruned += 1
                keep.extend(row)
                row = keep
        self.head = Sequence(r,row,self.head)

    def advance(self):
        chosen = self.head.best
        x = chosen.row[0]
        if x.count:
            # One already announced item is extracted. Its children
            # were inserted at the time its lower witness was lost.
            x.count -= 1
            self.paid += 1
            return []
        chosen.row.popleft()
        before = []
        seq = self.head
        while seq is not chosen:
            before.append(seq)
            seq = seq.after
        if chosen.row:
            chosen.fix()
        elif before:
            before[-1].after = chosen.after
        else:
            self.head = chosen.after
        for seq in reversed(before):
            seq.fix()
        out,stack = [x],[x.waiting]
        while stack:
            group = stack.pop()
            if group:
                a,y,b = group
                out.append(y)
                stack.extend((a,b))
        self.announced += len(out)-1
        return out


def take(heap,k,counters):
    """Extract the k least, leaving them unordered. No cost bits are read."""
    assert 1 <= k <= heap.size
    if k == 1:
        picked = [heap.best.v]
    else:
        q = Soft()
        pool = []

        def push(row,i):
            if i < len(row):
                q.insert(Item(row,i))
                pool.append(row[i])

        def roots(node):
            if node is not None:
                row = [(u.key.x,u.v,u) for u in ring(node)]
                counters.heapified += len(row)
                heapify(row)
                push(row,0)

        roots(heap.best)
        for _ in range(k):
            for x in q.advance():
                # Two children in the binary heap on siblings and at
                # most one child representing the actual children.
                push(x.row,2*x.i+1)
                push(x.row,2*x.i+2)
                roots(x.row[x.i][2].child)
        assert 0 <= 16*(q.announced-q.paid) <= q.inserts
        assert k <= len(pool) == q.inserts <= 4*k+2
        counters.pruned += q.pruned
        counters.announced += q.announced
        counters.paid += q.paid
        cut = select(pool,k-1)
        picked = [entry[1] for entry in pool if not cut < entry]
    assert len(picked) == k
    heap.discard(picked)
    return picked
