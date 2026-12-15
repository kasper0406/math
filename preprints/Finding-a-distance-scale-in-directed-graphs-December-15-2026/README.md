# Finding a distance scale in directed graphs

15 December 2026 · [Six-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/scale_search.py) · [Lean preservation theorem](lean/ScaleReach.lean#L84)

A directed cycle search helps turn approximate distances into exact answers. The main question here is how to avoid repeatedly scanning the same acyclic region during that search.

**Result.** Write $M=m+n$. Contract zero-length strong components and discard loops, keeping one representative's prediction $h$ per component. Let $B$ be the spread of $d-h$ on reachable representatives and let $\mu$ be the minimum mean arc length of a directed cycle. Take fixed integers $1\le c\le D$. When $B\le c\mu$, deterministic exact distances take

$$
O_{c,D}\bigl(M+f(1+\log^*(2+f))\bigr).
$$

To define $f$, keep only arcs with $h(x)+w-h(y)<B/D$. Forget their directions, retain parallel edges and count how many edges must be removed to get a forest. The algorithm learns a scale without being given $B$, $\mu$, $f$ or a sorted order. The bound is linear whenever $f(1+\log^*(2+f))=O(M)$. Zero is a permitted prediction at every vertex.

**How the search works**

1. Use a median to classify at least half the unresolved arcs. Keep an acyclic graph of the accepted low arcs.
2. Keep the endpoints of unresolved arcs. Delete other sources and sinks and replace paths through other vertices with one incoming and one outgoing arc by single arcs. Preserving reachability between the remaining endpoints suffices for all future cycle tests.
3. When the compressed graph becomes large compared with the number of unresolved arcs, try the last accepted scale on the original instance. A failed test under the promise bounds the size of the remaining graph by $10f$.
4. Finish that search with [Eppstein’s bottleneck algorithm](https://arxiv.org/pdf/2507.04538#page=11) and apply a final interval test. A failed final check outside the promise invokes ordinary heap Dijkstra.

The standalone minimum cycle bottleneck algorithm has the analogous bound with cycle rank on keys strictly below the answer. It handles arbitrary signed comparable keys. See [the earlier interval note](../Learning-distance-errors-in-shortest-paths-December-15-2026/) and [Goranci, Henzinger and Peng](https://arxiv.org/abs/1702.01136) on terminal reachability. No priority claim or external review is implied.

**Open.** A complete forward graph with zero arc lengths, a long return and an extra source can keep a quadratic number of incidences through compression. The same phenomenon occurs with strictly positive lengths. On an 87-vertex test all 3,657 arcs survive. This limits the proposed reduction. That example has easy distances, and it gives no lower bound for arbitrary algorithms.

## Verification

| Module | What Lean checks |
|---|---|
| [ScaleReach](lean/ScaleReach.lean#L84) | Equivalence of cycle tests for any added arcs on the terminals, assuming the permanent DAGs have the same terminal reachability. |
| [ScaleCount](lean/ScaleCount.lean) | Bounds from degrees and cycle rank, including the geometric charge and the remainder size. |
| [ScaleProbe](lean/ScaleProbe.lean#L32) | A failed strict-DAG solve forces the threshold below or equal to the error spread. Width and anchor arithmetic. |
| [ScaleTrigger](lean/ScaleTrigger.lean#L28) | Tied thresholds, the strict low subgraph, the trigger alternative and the final width. |

The construction of these hypotheses, chain suppression, total runtime and correspondence to the reference program remain paper arguments. The repository includes the dependencies for the slot pass. The formalization does not certify the complete executable or a general linear-time result.

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Finding-a-distance-scale-in-directed-graphs-December-15-2026
python3 -B checks/verify.py
python3 -B checks/scale_check.py
~~~

The standalone replay checks eight modules and 39 axiom reports. The [tests](checks/scale_check.py) cover 4,096 exhaustive and 1,800 random cycle instances, 7,200 subsets of terminal arcs, 2,400 shortest-path cases satisfying the promise with fallback disabled, 2,400 arbitrary predictions, a chain of 10,000 vertices and dense families with zero and positive lengths. These are finite checks.

From the checks directory call `solve(n, edges, starts, h, c=1, factor=None, fallback=True)` in `scale_search.py` to obtain distances and counters. The factor parameter is $D$ and defaults to $c$. Vertices are indexed from zero. Arcs are triples of tail, head and cost. Use `None` for an absent start and integers or fractions for exact finite values. For the standalone bottleneck value use `minimum_bottleneck(n, [(x, y, Key(w)), ...])`. Its return value is a comparison key or `None` for a DAG.
