# An iterated logarithm for directed shortest paths

15 December 2026 · [Seven-page proof](paper.pdf) · [LaTeX](build/paper.tex) · [Algorithm](checks/interval_seeds.py) · [Lean correctness](lean/IntervalVerify.lean#L115) · [Lean work bound](lean/IntervalTree.lean#L142)

For exact single-source distances in a directed graph, suppose all lengths are covered by two positive intervals $[a,2a]$ and $[p,2p]$. The gap is arbitrary, all arc lengths may be different, and there is no restriction on arc directions. The deterministic worst-case bound in the comparison–addition model is

$$
O\big((m+n)(1+\log^* n)\big).
$$

Here $\log^*$ counts base-two logarithms until the argument is at most one. This improves the $4^{\log^* n}$ factor in the [previous algorithm](../Directed-shortest-paths-with-two-weight-ranges-December-15-2026/) for the same problems. It still grows with graph size.

The key subproblem has lengths in **one** interval $[a,2a]$ and arbitrary nonnegative starting costs $c(x)$, including missing starts. We return $\min_x (c(x)+\operatorname{dist}(x,v))$ at each vertex $v$. The [two-way reduction](../Shortest-paths-with-separated-weight-ranges-December-15-2026/) explains why this suffices.

## How to avoid multiplying the work at every level

For a strongly connected component of size $s$ with at least one start, put $k=\lceil\log_2(2s)\rceil$. In linear time the algorithm constructs lower estimates $\ell$ within $5ka$ of every distance, with $\ell(y)\le\ell(x)+w(x,y)$ on every arc.

* A starting cost can travel for free through small blocks. Once its origin has won blocks totaling at least $k$ vertices, locate its unit cell by binary search. From that point, new extensions of this offer pay the actual arc lengths. A branch sent earlier retains a bounded error.
* On marked cycles, round down the estimated offers once. An ordinary unit-cell scan propagates these offers. Taking the minimum of the two estimates gives the directed inequalities everywhere.
* Prune arcs with large label differences. A vertex's true answer now belongs to one of two neighboring cells in a coarse grid. Group cells into windows, choosing the shift with the least repeated weight. Each vertex weighs one plus its outdegree. At most a $1/k$ fraction of input size is duplicated.
* Recurse for exact distances from the original starts and exact crossing offers. The ceiling logarithm of the cost span at least halves when large, so all overlap factors together have bounded product.

## Limits

In a bidirected unit star with center start zero and all leaf starts nine, the current solver repeatedly visits the entire graph. That costs $\Omega(n\log^* n)$ for this algorithm. The example is solvable in linear time. It gives no general lower bound.

There is no claim of linear time for general directed or undirected graphs, or even for this two-range directed case. See the [proof](paper.pdf) for related work. No priority claim is made.

## Checks

| File | Mechanically checked statement |
|---|---|
| [IntervalEstimate](lean/IntervalEstimate.lean) | Witness error for tokens and carries, rounding and the directed inequalities after recombination. |
| [IntervalFilter](lean/IntervalFilter.lean) | Monotonicity of error on tight paths, pruning by walk replacement, membership in adjacent cells and transfer across a window. |
| [IntervalVerify](lean/IntervalVerify.lean) | Exactness for all executions satisfying the semantic rules, using unit cells, topological splits, filters and intervals. |
| [IntervalTree](lean/IntervalTree.lean) | The work recurrence under explicit child mass and size hypotheses. |

The paper proves production of the traces, partition and grid invariants, the concrete work charges, the two-range reduction and the RAM analysis. The Lean files do not certify the Python code or the complete runtime. The program uses dictionaries where the deterministic analysis uses scratch arrays indexed by dense integer names.

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Directed-shortest-paths-with-an-iterated-logarithm-December-15-2026
python3 -B checks/verify.py
python3 -B checks/interval_check.py
~~~

The verifier compiles and replays ten modules and audits 55 declarations. The tests compare against a separate heap implementation on 19,683 three-vertex cases, 500 branching trials, 750 two-range trials, long paths, stars, fractional lengths and large gaps. At internal refinement nodes the audit also checks the estimate inequalities. These are finite checks.

The entry points are `one_range(n, edges, seeds)` and `two_ranges(n, edges)`, both returning distances and work counters. Vertices are numbered from zero, the single source is zero, each arc is a triple of tail, head and cost, and `None` denotes infinity. Use exact arithmetic for comparisons that involve equalities.
