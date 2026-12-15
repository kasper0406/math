# Batch entropy in directed shortest paths

15 December 2026 · [Eight-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/profile_batches.py) · [Lean correctness](lean/ProfileBatch.lean#L132) · [Lean frontier bound](lean/ProfileRange.lean#L112)

**Prediction errors can be large and still cheap to correct.** Suppose a finite label $\ell$ is below the starting costs, and $\ell(y)\le\ell(x)+w$ for every directed arc $x\to y$ of length $w$. Choose $b>0$ such that the arcs satisfying $\ell(x)+w<\ell(y)+b$ form a directed acyclic graph. The minimum arc length works whenever all lengths are positive.

Partition the $N$ reachable vertices into classes of sizes $s_i$ in each of which the spread of the errors $d(v)-\ell(v)$ is at most $b$. Exact distances are computable deterministically in the comparison–addition model in total time

$$
O\left(m+n+\sum_i s_i\log\frac{N}{s_i}\right).
$$

The algorithm receives the labels and width. It discovers its own batches. The classes in the bound may be chosen after the fact. Two tight error groups give linear time even if they are separated by an enormous gap and every distance is distinct.

The note also gives a version with individual thresholds. After contracting zero-length strongly connected components, a feasible profile can always be constructed in linear time. Its batch entropy can be large. The general deterministic linear-time problem and the unrestricted directed lower bound remain open.

## A density tradeoff for two positive ranges

Take one source in a directed graph with positive lengths covered by two factor-two intervals, or arbitrary starting costs in one such interval. Put $L_0(n)=n$ and $L_{i+1}(n)=\max(1,\lceil\log_2 L_i(n)\rceil)$. For every integer $j\ge0$, the bound is

$$
O\left((j+1)(m+n)+nL_{j+2}(n)\right).
$$

The constant is uniform in $j$. For any fixed $j$, the bound is linear whenever $m\ge nL_{j+2}(n)$. Choosing a growing $j$ increases the edge cost. The [earlier algorithm](../Directed-shortest-paths-with-an-iterated-logarithm-December-15-2026/) still gives $O((m+n)(1+\log^* n))$ in this setting.

The [hybrid solver](checks/interval_seeds.py) runs at most $j$ refinements before switching to threshold batches. At each refinement, the shift keeps both repeated vertex counts and repeated incidence counts small. At the switch, an artificial starting cost at the cutoff makes the additive estimate valid even for vertices beyond the cutoff. The solver drops all answers at that boundary.

## Why batching helps

* Two Fibonacci heaps find the next time and the vertices already ready. A sparse binary tree of ranks also visits vertices that first become ready inside the batch.
* Each batch of size $k$ incurs $O(k(1+\log(n/k)))$ work in addition to the linear total for graph operations and key decreases. The heap analysis builds on [Sandlund and Zhang](https://arxiv.org/abs/2011.11772).
* Each narrow error class meets at most two uniform-width batches. This controls the total work by the entropy of the classes.
* Reporting these batches in order can force sorting on a family of private vertex pairs. The exact distance vector on that family is easy to compute directly. The lower bound is for that schedule only.

For prior approaches to entropy in shortest paths see [Takaoka and Nakagawa](https://www.jstage.jst.go.jp/article/ipsjjip/18/0/18_0_227/_article). For earlier incoming-edge criteria see [Kainer and Träff](https://arxiv.org/pdf/1903.12085#page=10). We make no priority claim.

## What Lean checks

| Module | Scope |
|---|---|
| [ProfileBatch](lean/ProfileBatch.lean) | The minimum pending offer, propagation through increasing ranks, the exact set settled, progress and correctness when pending offers run out. |
| [ProfilePlan](lean/ProfilePlan.lean) | Maximum thresholds for a fixed order and ceiling, uniform widths and the obstruction to meeting three batches. |
| [ProfileCharge](lean/ProfileCharge.lean) | Bounds on tags in a binary tree and external heap children under explicit level and rank hypotheses. |
| [ProfileRange](lean/ProfileRange.lean) | Clipping by artificial starts, the resulting error, span recurrence and total mass at a frontier under the child size bounds. |

Constructing the traces, priority queue and traversal invariants, the entropy argument, the overall runtime and the restricted sorting lower bound are paper proofs. The Python program is outside Lean. This note has not been independently peer reviewed.

## Reproduce

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Batch-entropy-in-directed-shortest-paths-December-15-2026
python3 -B checks/verify.py
python3 -B checks/profile_check.py
python3 -B checks/profile_range_check.py
~~~

Ten Lean modules, 67 axiom reports. The tests include 12,288 small nonnegative instances with all source choices, 4,000 randomized profile solves, 1,600 heap deletion trials, 600 online traversal tests, 2,400 randomized range solves and additional adversarial inputs. Counts of tree marks, heap visits and scans measure different operations. They are neither time measurements nor proofs of the bounds.

The general solver in `profile_batches.py` provides `distances(n, edges, source=0)` and `solve(n, edges, seeds, low, width=b)`. The first handles zero cycles. The second takes a feasible prediction and requires the acyclicity test. The hybrid entry points in `interval_seeds.py` are `one_range(n, edges, seeds, batch_depth=j)` and `two_ranges(n, edges, batch_depth=j)`. Omit the depth to use the previous recursion. All four return a vector and counters. Vertices are indexed from zero, arcs are triples of tail, head and cost, and `None` represents infinity. Use integers or rational numbers for exact tests.
