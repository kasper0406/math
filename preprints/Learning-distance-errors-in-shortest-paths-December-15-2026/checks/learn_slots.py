"""Exact shortest paths using per-vertex interval lists or arbitrary forecasts.

Arcs are triples (tail,head,cost). None is infinity. Use integers or fractions.
No division, subtraction, inspection of bits or hashing of real costs.
"""
from dataclasses import dataclass, field
from heapq import merge

from walk_windows import components, heap_finish


@dataclass
class Work:
    passes: int = 0
    slots: int = 0
    comparisons: int = 0  # iterations of the two-list scan, not all comparisons
    links: int = 0
    misses: list = field(default_factory=list)
    heap: bool = False
    arcs: int = 0  # in heap fallback


@dataclass(eq=False, frozen=True)
class Key:
    """Value p minus q, with after=True just after the value (singleton end)."""
    p: object
    q: object = 0
    after: bool = False

    def __lt__(self, y):
        a, b = self.p+y.q, y.p+self.q
        return a < b or (
            not self.after and y.after and not b < a)

    def plus(self, w):
        return Key(self.p+w, self.q, self.after)


def cells(centers, b):
    """Cover [c-b, c+b] for every sorted center c, with disjoint slots."""
    row = []
    for c in centers:
        if not 0 < b:
            if not row or row[-1][1] < c:
                row.append((c, Key(c.p, c.q, True)))
            continue
        left = Key(c.p, c.q+b)
        for right in (c, c.plus(b), c.plus(b).plus(b)):
            if row and left < row[-1][1]:
                left = row[-1][1]
            if left < right:
                row.append((left, right))
            left = right
    return row


def contains(interval, z):
    a, b = interval
    return not Key(z) < a and Key(z) < b


class CyclicSlots(ValueError):
    """The proposed widths failed the acyclicity test."""


def scan(edges, seeds, rows, work=None):
    """One pass. Rows have sorted nonoverlapping pairs of Key boundaries.
    Return tentative labels and either None (exact), or (vertex, exact cost).
    A cyclic graph of slots is rejected, even if some slots would be empty.
    """
    if work is None:
        work = Work()
    work.passes += 1
    base, slots, owner = [], [], []
    for v, row in enumerate(rows):
        base.append(len(slots))
        for lo, hi in row:
            if not lo < hi or (len(slots) > base[-1] and lo < slots[-1][1]):
                raise ValueError("Invalid or overlapping slots")
            slots.append((lo, hi))
            owner.append(v)
    work.slots += len(slots)
    links = [[] for _ in slots]
    need = [0]*len(slots)
    for x, y, w in edges:
        if w < 0:
            raise ValueError("Negative weight")
        a, b = rows[x], rows[y]
        i = j = 0
        while i < len(a) and j < len(b):
            work.comparisons += 1
            l, r = a[i][0].plus(w), a[i][1].plus(w)
            u, v = b[j]
            if l < v and u < r:
                links[base[x]+i].append((base[y]+j, w))
                need[base[y]+j] += 1
                work.links += 1
            if not v < r:
                i += 1
            if not r < v:
                j += 1
    todo = [i for i, t in enumerate(need) if not t]
    value = [None]*len(slots)
    out = [None]*len(seeds)
    for i in todo:
        x = owner[i]
        z = seeds[x]
        if z is not None and contains(slots[i], z) and (value[i] is None or z < value[i]):
            value[i] = z
        t = value[i]
        if t is not None and (out[x] is None or t < out[x]):
            out[x] = t
        for j, w in links[i]:
            if t is not None:
                z = t+w
                if contains(slots[j], z) and (value[j] is None or z < value[j]):
                    value[j] = z
            need[j] -= 1
            if not need[j]:
                todo.append(j)
    if len(todo) != len(slots):
        raise CyclicSlots("Cyclic slot dependencies")

    # A full Bellman check, including absent labels and unrepresented starts.
    offers = list(seeds)
    for x, y, w in edges:
        if out[x] is not None:
            z = out[x]+w
            if offers[y] is None or z < offers[y]:
                offers[y] = z
    bad = None
    for v, z in enumerate(offers):
        if z is not None and (out[v] is None or z < out[v]):
            if bad is None or z < bad[1]:
                bad = (v, z)
    return out, bad


def solve(n, edges, seeds, forecasts, *, fallback=True, widths=None):
    """One or more forecasts per vertex, with no validity conditions.
    Optional widths are indexed by vertex and used at zero-SCC representatives.
    A cycle causes a heap restart, or raises CyclicSlots if fallback=False.
    When fallback=False, use only learning, even for many distinct errors.
    """
    edges = list(edges)
    if not (n > 0 and n == len(seeds) == len(forecasts) and all(forecasts)):
        raise ValueError("Supply at least one forecast per vertex")
    if any(w < 0 for _, _, w in edges):
        raise ValueError("Negative weight")
    comp = components(n, [(x, y, w) for x, y, w in edges if not 0 < w])
    reps = [x for x in range(n) if comp[x] == x]
    arcs, starts, width = [], [None]*n, [None]*n
    for x, y, w in edges:
        x, y = comp[x], comp[y]
        if x != y:
            arcs.append((x, y, w))
            if width[y] is None or w < width[y]:
                width[y] = w
    for x, z in enumerate(seeds):
        v = comp[x]
        if z is not None and (starts[v] is None or z < starts[v]):
            starts[v] = z
    if widths is not None:
        if len(widths) != n or any(w < 0 for w in widths):
            raise ValueError("Widths must be nonnegative and indexed by vertex")
        width = list(widths)
    for v in reps:
        if width[v] is None:
            width[v] = 0
    work = Work()
    centers = [[] for _ in range(n)]
    r = max(len(forecasts[v]) for v in reps)
    while True:
        rows = [cells(centers[x], width[x]) for x in range(n)]
        try:
            out, gap = scan(arcs, starts, rows, work)
        except CyclicSlots:
            if not fallback:
                raise
            out, work = heap_finish(n,arcs,starts,False,work)
            break
        if gap is None:
            break
        v, z = gap
        work.misses.append(gap)
        i = len(work.misses)
        if fallback and (n+len(edges))*r*r*i*(i+r.bit_length()) > n*n.bit_length()+len(edges):
            out, work = heap_finish(n, arcs, starts, False, work)
            break
        for u in reps:
            new = sorted(Key(z+a, b) for a in forecasts[u] for b in forecasts[v])
            centers[u] = list(merge(centers[u], new))
    return [out[comp[x]] for x in range(n)], work
