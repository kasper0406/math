# Simultaneous corrections for shortest paths

15 December 2026 · [Eight-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/gap_prefix.py) · [Lean comparison theorem](lean/SimCharge.lean#L66) · [Lean path guarantee](lean/SimTrail.lean#L88)

A single relaxation may give correct distances at thousands of vertices. The algorithm finds the longest correct initial segment in distance order, without ordering its members or repeatedly scanning all tentative labels.

## Bound

Take nonnegative real weights accessed by addition and comparison. For an undirected edge give both arcs. Each vertex may have a starting cost and an optional second starting cost called the base. Prior walk lengths can be used as the base without affecting any true answers.

Contract zero-length strong components. Fix a topological rank of the remaining zero arcs to break ties. List the $N$ vertices whose true distance strictly improves the base, in increasing order of true distance. In any contiguous partition of that list, require every vertex to get its optimum from its start or by one tight edge from a prior block or an initially correct vertex.

For **every** such partition with sizes $L_i$, the deterministic total time is

$$
O\left(m+n+\sum_i L_i\log(N/L_i)\right)
$$

in linear space. The solver receives neither the order nor the partition. Each allowed comparison block meets at most two greedy blocks. The total comparison of the rounded logarithmic charges costs at most two extra binary digits per vertex.

The [selection routine](checks/gap_select.py) extracts unordered groups of increasing sizes from a Fibonacci heap. A weighted median test defers expensive rows until safe. On a 4,096-layer test a hub returned to the heap 4,095 times and its row was read once in validation.

## Predictions

Order by true distance minus a prediction and break ties as above. If each vertex needing correction has an optimal start or a tight incoming edge from an initially correct vertex or an earlier vertex in this order, the same bound applies to the new order. Other edges can have negative reduced cost. With arbitrary predictions the solver runs an exact ordinary repair afterward. Even when repair is needed elsewhere, a vertex with one forward shortest route has its exact answer after one pass. A route with at most $k$ backward steps suffices after $k+1$ passes with that forecast. This counts passes only.

A breadth-first tree provides an inexpensive forecast by copying the cost of the first edge of each branch to all its members.

| Test family | Ordinary batches | First-edge forecast batches |
|---|---:|---:|
| 2,048 two-edge spokes with separated distances | 2,050 | 2 |
| 513 branching trees of depth 4 | 2,054 | 5 |
| 67 branching trees of depth 7 | 471 | 8 |
| 1,024 three-edge spokes with separated middle distances | 1,027 | 1,026 |

The forecast puts the source in the base and the ordinary test gives it as a start. The counts apply to the tested directed and undirected versions. These are batch counts, not timings. The last family can force sorting on both versions, while indexed distances are trivial.

## Lower bound with ordering restrictions

Independent leaves have costs in $q=2^h$ classes. A separate path puts two consecutive markers between each pair of classes. Requiring each pair to be in strictly different ordered batches lets the schedule reveal the class of every leaf that respects the marker order. With at most $b$ exceptional leaves among $r$ the worst-input expected comparison bound is at least

$$
((r-b)h-r)\log 2/\log 3 .
$$

For no exceptions the sharper bound is $rh\log 2/\log 3$. For fixed positive class multiplicities the log of the multinomial count matches the upper entropy charge up to linear overhead. The graph admits an immediate linear-time indexed solution. No general superlinear lower bound follows.

## Verification

| File | Lean scope |
|---|---|
| [SimPrefix](lean/SimPrefix.lean#L53) | Correct active prefix, unavailable optimal witness at the first missed vertex, removal of precisely the selected work. |
| [SimCharge](lean/SimCharge.lean#L66) | Sum of rounded logarithmic charges compared with any allowed partition under the release and stopping hypotheses. |
| [SimScore](lean/SimScore.lean#L27) | Earliest missing optimum produces a forward signal when an earlier tight witness exists. |
| [SimTrail](lean/SimTrail.lean#L88) | Domination along compatible walks in an abstract execution and the guarantee for repeated passes with exceptions. |
| [Transfer](lean/Transfer.lean#L77) and [Trace](lean/Trace.lean) | Decoding, capacity per ternary comparison leaf with a bounded number of exceptions and total comparison inequality. |

Constructing the traces from the solver, reduction of graphs to the transcript model, variable-error coding, randomized averaging and the total runtime remain paper arguments. The programs are reference implementations. No priority claim or external review is implied.

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Simultaneous-corrections-for-shortest-paths-December-15-2026
python3 -B checks/verify.py
python3 -B checks/prefix_check.py
python3 -B checks/forecast_check.py
python3 -B checks/split_check.py
~~~

The standalone replay covers 12 modules and 53 axiom reports. The tests include 24,576 three-vertex cases with exhaustive partitions, 5,000 random graphs, 2,500 forecast cases with an independent shortest-path check, selection with repeated decreases, and decoding all 1,024 five-letter words over four classes and 720 permutations in both graph models. In the 2,500-case run, 1,679 random forecasts required repair. The additional test that derives forecasts from oracle answers checks the theorem only. It is not a forecast construction for unknown answers.

From the checks directory call `gap_prefix.distances(n, edges, source=0, base=None, prediction=None)` for indexed distances and counters, `gap_prefix.rooted(n, edges, source=0)` for the automatic forecast or `gap_prefix.solve(n, edges, starts, base=None, prediction=None)` for multiple starts. Use zero-based indices, arc triples of tail, head and cost, and `None` for absent costs. Use exact integers or fractions.

See [Kainer and Träff](https://arxiv.org/abs/1903.12085) for safe simultaneous settlement, [Sandlund and Zhang](https://arxiv.org/abs/2011.11772) for selectable heaps, [Kaplan et al.](https://arxiv.org/abs/1802.07041) and [Brodal](https://cs.au.dk/~gerth/slides/sosa21.pdf) for the selection methods, [Takaoka and Nakagawa](https://www.jstage.jst.go.jp/article/ipsjjip/18/0/18_0_227/_article) for entropy of acyclic parts, and the [earlier tight-run note](../Adaptive-shortest-paths-from-tight-runs-December-15-2026/) for path trials.
