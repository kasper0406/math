# Adaptive shortest paths from tight runs

15 December 2026 · [Eight-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/path_runs.py) · [Lean stopping rule](lean/RunStop.lean#L51) · [Lean accounting](lean/RunCharge.lean#L66)

When consecutive vertices in distance order are connected by a shortest-path edge, a solver can try following the path and check many answers together. No predicted distances, paths or partition are supplied.

## Distances and order

Use a directed multigraph with nonnegative real lengths accessed by addition and comparison. For an undirected input give both directions. Each vertex can have its own finite cost of starting there, or none. Single-source distances use one start of zero.

Contract zero-length strong components and discard loops. Break ties in distance by a fixed topological order of the remaining zero arcs. Break the resulting order of $N$ reachable representatives into runs whenever consecutive vertices $x,y$ have no arc satisfying $d(x)+w(x,y)=d(y)$. If the run lengths are $L_i$, the deterministic total time is

$$
O\left(m+n+\sum_i L_i\log(N/L_i)\right)
$$

with linear space. A shortest path through all but a constant number of reachable representatives suffices for linear time. The algorithm also handles disconnected inputs. It reports distances at the original vertices.

Each trial follows the cheapest extension, stopping before inspecting the row that uses up its budget. The solver checks the proposed answers against pending offers and earlier proposed rows. The first rejected vertex signals the end of a run. In particular a long rejected row need never be read speculatively. The [batch deletion bound](https://arxiv.org/abs/2011.11772) then gives the entropy estimate.

## Indexed distances alone

The [second solver](checks/gap_rows.py) chooses a cheapest offer that improves a label. Both the endpoint and the offering tail have exact costs at that step. The solver may also assign tentative costs to unlabelled neighbors of that tail in the same batch. Replacing an existing label requires exactness. After adjacency construction this gives at most $3m$ row inspections. Heap operations still contribute $O(\sum_i b_i(1+\log(n/b_i)))$ for deletion batch sizes $b_i$ with $\sum_i b_i\le 2n$.

* On a star the second solver can process every leaf in one batch.
* On a path feeding a hub with many exits, removing the cap on provisional updates can cause quadratic work. With 1,537 arcs the reference tests record 265,218 arc inspections before the cap and 3,586 after.
* **Obstruction for both solvers.** Subdivide each spoke once. Use arbitrary distinct first lengths in $(1,2)$ and second lengths all equal to two. The two solvers each reveal the sorted permutation. Computing indexed distances on this tree is linear. The example gives no superlinear lower bound for general shortest paths.

## One-sided reachability in directed cycle tests

The [cycle reduction](checks/tail_paths.py) also addresses the residual problem from [Finding a distance scale in directed graphs](../Finding-a-distance-scale-in-directed-graphs-December-15-2026/). In a fixed DAG with $q$ pending arcs, adding a subset creates a cycle precisely when the relation from pending heads to reachable pending tails contains a cycle on that subset of arc identifiers. If all distinct tails or all distinct heads fit on $k$ chains of the fixed DAG, we can detect this condition and find the first cyclic prefix in $O(kA+k^2q)$ time, where $A$ counts all input vertices and arcs. The solver constructs the chains.

For fixed $k$ this removes the iterated-logarithm step in the earlier scale algorithm on qualifying inputs. Its prediction-spread hypothesis still applies. The 87-vertex dense test shrinks from 3,744 vertices and arcs combined to 367 on the first projection. A sparse example with incomparable endpoints requires 18 chains. The general width can grow.

## Verification

| Module | What Lean checks |
|---|---|
| [RunKey](lean/RunKey.lean#L67) | Correctness of the entire prefix strictly before the first gap, from attainability and strict progress along arcs. |
| [RunStop](lean/RunStop.lean#L51) | Omitting the last row, including its endpoint, and the lack of a tight continuation at an interruption, given the greedy inequality. |
| [RunCharge](lean/RunCharge.lean#L66) | The integer entropy inequality for a trace satisfying the trial rules. [ProfileCharge](lean/ProfileCharge.lean) checks the heap boundary estimate under its size hypotheses. |
| [RunGap](lean/RunGap.lean) | Exactness of the two ends of a minimum improving offer, and stability under future walk offers. |
| [ScaleTail](lean/ScaleTail.lean#L64) | Cycle equivalence under preservation of head-to-tail reachability and the suffix rule on a chain. |

The trace construction, data structures, min-cost flow, full running times and connection to the reference programs remain paper arguments. No priority claim or external review is implied. See Sections 7 and 8 for prior work including [distance ordering](https://arxiv.org/abs/2311.11793), [entropy of acyclic parts](https://www.jstage.jst.go.jp/article/ipsjjip/18/0/18_0_227/_article), [consistency in shortest paths](https://www.cs.cmu.edu/afs/cs/Web/People/maxim/files/aij04.pdf) and [maximum coverage by chains](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.108).

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Adaptive-shortest-paths-from-tight-runs-December-15-2026
python3 -B checks/verify.py
python3 -B checks/run_check.py
python3 -B checks/gap_rows.py
python3 -B checks/tail_check.py
~~~

The standalone replay covers ten modules and 45 axiom reports. Both distance solvers are checked against ordinary heap Dijkstra on 12,288 three-vertex cases. There are also 4,000 random trials of the path solver, 2,000 of the gap solver and structured stress cases. The cycle tests include all 32,768 choices of a five-vertex forward DAG and marked subset, 1,400 random prefix comparisons and 53,470 checks of subsets of query arcs. These checks are finite evidence.

From the checks directory use `path_runs.distances(n, edges, source=0)` for a single source. The return value is a distance list and counters. For arbitrary starting costs use `path_runs.shortest(n, edges, starts)` or `gap_rows.solve(n, edges, starts)`. Vertices are indexed from zero. Edges are triples of tail, head and cost. Use integers or fractions and `None` for infinity. Pass `chain_cap=k` to `scale_search.solve` or `scale_search.bottleneck` to enable the bounded chain test. Its default of zero preserves the earlier solver.
