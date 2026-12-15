# Learning distance errors in shortest paths

15 December 2026 · [Seven-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Exact offsets](checks/learn_points.py) · [Noisy predictions](checks/learn_slots.py) · [Lean result](lean/PredictTrace.lean#L37)

**Two unknown offsets suffice for deterministic linear time.** Suppose each reachable vertex has an arbitrary guess $h(v)$ for its distance, and the true errors $d(v)-h(v)$ take two distinct values. The offsets can be arbitrarily far apart and of opposite signs. Their classes can alternate all the way along a shortest path. Neither offset nor any membership information is given to the algorithm.

The graph can be directed or undirected, with nonnegative real weights accessed by addition and comparison. Starts may be arbitrary nonnegative costs. One zero start gives single-source shortest paths. The answer is indexed by vertex.

## Results

* With $K$ distinct errors, the [incremental solver](checks/learn_points.py) takes $O((m+n)(1+K))$ time and linear space. A vertex publishes a given candidate value at most once.
* With at most $r$ guesses per vertex and $k$ narrow error groups, the [interval solver](checks/learn_slots.py) takes $O((m+n)(1+r^2 k(k+\log(1+r))))$ time. The good guess can differ between vertices. A group is narrow if the difference between any two chosen errors is at most the smaller of the two vertices' tolerances.
* After contracting zero-weight strong components, the smallest incoming length at each representative always works as its tolerance, with zero at a vertex lacking incoming arcs. More generally, the sum of tolerances on every directed cycle can be as large as its length. This permits tolerances exceeding individual incoming weights. The solver checks the actual interval dependencies.
* With one guess, if the error spread is at most a fixed multiple of the minimum cycle mean on the contracted graph, an unknown scale suffices for $O((m+n)(1+\log^*(m+n)))$ time. This paper reduction uses [Eppstein, Theorem 11](https://arxiv.org/pdf/2507.04538#page=11). It is linear if the reduced lengths are supplied in sorted order.

The key observation is that a minimum improving offer is exact at its head whenever all published labels are walk costs. Once improvements at covered values have been exhausted, this gives a genuine missing error. In the interval solver each such observation covers an entire hidden group. The [earlier entropy result](../Batch-entropy-in-directed-shortest-paths-December-15-2026/) requires feasible predictions and gives a different tradeoff.

**Limit.** A unit path with predictions $h(i)=-11i$ forces both uncapped learning rules to make $n$ discoveries. The default heap fallback bounds time by $O(m+n\log(n+1))$. Finding sufficiently informative guesses or short lists of candidates in linear time remains open here, as do an unrestricted linear algorithm and a general superlinear lower bound.

## Certificate boundary

| Lean module | What is checked |
|---|---|
| [PredictBase](lean/PredictBase.lean#L46) | The minimum improving offer is a missing optimum. No gaps implies exact output, including unreachable vertices. |
| [PredictPoint](lean/PredictPoint.lean#L51) | Walk witnesses, preservation of minimum offers, correctness at an empty worklist under the stated closure condition, and bounds on publications and backward moves. |
| [PredictSlot](lean/PredictSlot.lean#L38) | A pass satisfying the ranked slot rules meets the closure condition. Coverage suffices. Endpoint inequalities support the ranking argument. |
| [PredictTrace](lean/PredictTrace.lean#L37) | Failed passes in a history satisfying the expansion rule map injectively into the hidden groups. Three intervals cover both tolerance endpoints. |

The construction of traces, data structures, contraction, cycle arguments, unknown-scale reduction, total runtime and correspondence to Python are paper proofs. The reference solvers implement the two learning algorithms with optional heap caps. The separate unknown-scale reduction has no implementation here. The note has not been independently peer reviewed. We make no priority claim. Prior approaches include [Lifelong Planning A*](https://www.cs.cmu.edu/afs/cs/Web/People/maxim/files/aij04.pdf), [Learning-Augmented Priority Queues](https://proceedings.neurips.cc/paper_files/paper/2024/hash/e08e1a60c006ac3f0c9f953626b0f0c8-Abstract-Conference.html) and [warm-starting all-pairs distances](https://arxiv.org/abs/2607.00857).

## Replay

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Learning-distance-errors-in-shortest-paths-December-15-2026
python3 -B checks/verify.py
python3 -B checks/learn_check.py
~~~

The standalone replay checks six modules and 28 axiom reports. The tests include 12,288 graph and source combinations, 1,800 randomized interval instances, 1,500 partial covers, 500 cycle-width certificates and 3,000 randomized exact-offset instances with capped replays. The oracle is a separate binary-heap Dijkstra implementation.

From the checks directory, call `solve_points(n, edges, seeds, h)` or `solve(n, edges, seeds, forecasts, widths=None)`. Each returns the distance vector and work counters. Vertices are indexed from zero. Edges are triples of tail, head and cost. Use `None` for an absent start. The first solver takes one value per vertex, the second a nonempty list per vertex. Use integers or fractions and pass `fallback=False` to isolate the learning rule. Invalid width advice producing cycles then raises `CyclicSlots`.
