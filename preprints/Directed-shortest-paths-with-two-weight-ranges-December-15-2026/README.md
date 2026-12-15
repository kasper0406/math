# Directed shortest paths with two weight ranges

15 December 2026 · [Seven-page proof](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/cycle_seeds.py) · [Lean correctness](lean/CycleVerify.lean#L62) · [Lean recurrence](lean/CycleTree.lean#L67)

**The direction of every arc is unrestricted.** In a directed graph with arbitrary positive lengths covered by two factor-two intervals, this note gives deterministic worst-case time

$$
O\big((m+n)\,4^{\log^* n}\big)
$$

for exact single-source shortest paths in the comparison–addition model. Here $\log^*$ counts base-two logarithms until the argument is at most one. For example, the lengths can all be different and belong to $[1,2]$ or $[10^{80},2\cdot10^{80}]$. No dependence on the gap appears in the bound. The output is indexed by vertex.

The same bound holds on a **single** positive factor-two interval with arbitrary nonnegative starting costs, including absent starts. With starting cost $c(x)$ at vertex $x$, the output at $v$ is the minimum over $x$ of $c(x)$ plus the distance from $x$ to $v$.

**Open.** The factor $4^{\log^* n}$ is unbounded. The analysis does not settle linear time even for these two problems. General nonnegative real weights remain outside the theorem. No general directed lower bound is claimed.

## Where the gain comes from

1. Stop a path-based component search whenever a cycle of small strongly connected blocks reaches a threshold $k$. Mark the entire cycle. After removing the marked vertices the remaining blocks are small and have a topological order.
2. First compute distances with arcs leaving marked vertices disabled. This gives the cost of reaching a first marked vertex. Restart on the original graph from those costs and take the minimum of the two answers. A shortest walk splits at its first marked vertex.
3. For a cost horizon of $L$ minimum arc lengths, take $k=\lceil\log_2 L\rceil$. One binary search per cycle places its least cost. Directed paths through its small blocks then place all the other offers into intervals of width $k$ minimum lengths. A cost can fall abruptly. Starting at the minimum bounds total backward movement of the pointer.
4. A bounded breadth-first search in each interval isolates the graph needed by the next recursive call. Each vertex occurs in at most three such searches. Including the first computation gives child input size at most four times the original size. The maximum span falls to at most $2\lceil\log_2 L\rceil$.

The [previous two-way reduction](../Shortest-paths-with-separated-weight-ranges-December-15-2026/) uses the seeded one-range problem to solve the two-range problem. It also gives **linear time** under a balance hypothesis within the light components. The current algorithm removes that hypothesis at the cost of the iterated-logarithm factor. The Python entry point for two ranges reuses that reduction, with local copies of its dependencies.

## What fails

* A directed chain with many two-arc returns can require a quadratic closed walk to visit every vertex. The new partition can take one cycle and leave the other return vertices as singletons.
* On a bidirected unit star with all starting costs zero, the current recursion repeatedly sees the entire graph, costing $\Omega(n\log^* n)$ for this algorithm. The example is solvable in linear time. It is an obstruction to the recursive schedule only.

## Verification

| Files | Scope |
|---|---|
| [CycleBase](lean/CycleBase.lean), [CycleSchedule](lean/CycleSchedule.lean) | First-visit decomposition, numerical upper offers, clipped pointer movement. |
| [CycleCut](lean/CycleCut.lean), [CycleRegion](lean/CycleRegion.lean) | Extending exact answers through one interval, hop radius and at most three appearances. |
| [CyclePass](lean/CyclePass.lean), [CycleTransfer](lean/CycleTransfer.lean) | Bounded passes, restart, and transfer through a topological split. |
| [CycleVerify](lean/CycleVerify.lean) | Capped correctness for every execution satisfying the trace rules. |
| [CycleTree](lean/CycleTree.lean) | Tower depth and sum of input sizes under explicit bounds on children. |

The paper proves the search and partition invariants, the construction of the semantic trace and the work recurrence for the concrete algorithm. Those links, the complete RAM running time and the executable code are outside Lean. The solver uses Python dictionaries where the deterministic analysis uses scratch arrays indexed by dense names.

With [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run from the repository root

~~~sh
cd preprints/Directed-shortest-paths-with-two-weight-ranges-December-15-2026
python3 checks/verify.py
python3 -B checks/cycle_check.py
~~~

The verifier compiles eight modules, checks 30 axiom reports and uses Lean's checker to replay the results. Only propositional extensionality, classical choice and quotient soundness are allowed.

[Tests](checks/cycle_check.py) cover all 4,096 loopless four-vertex digraphs at four thresholds, 6,000 randomized partitions and 12,000 solver comparisons against independent heap Dijkstra. They include rational lengths, ties, multiple arcs, absent starts and gaps above $10^{50}$. Additional families test a shortened final interval, the quadratic-walk graph, nested calls and a 65,537-vertex star. Tests corroborate the implementation and make no wall-clock performance claim.

From the checks directory

~~~python
from cycle_seeds import one_range, two_ranges

edges = [(0, 1, 2), (1, 2, 1), (2, 0, 1), (0, 2, 2)]
assert one_range(3, edges, [100, None, 3])[0] == [4, 6, 3]
assert two_ranges(4, edges + [(2, 3, 10**80)])[0] == [0, 2, 2, 10**80+2]
~~~

## Prior work

The partition uses [Gabow’s path-based SCC search](https://doi.org/10.1016/S0020-0190\(00\)00051-X) with a size threshold for removing a cycle of blocks. [Orlin et al.](https://www.cse.psu.edu/~kxm85/papers/kSSSP-JDA09.pdf) and [Koutis, Miller and Peng](https://arxiv.org/pdf/1102.4842#page=12) analyze few **distinct** lengths. [Duan et al.](https://arxiv.org/abs/2504.17033) use bounded multi-source subproblems. Recent general directed results include [Grishin and Zabokritskiy](https://arxiv.org/abs/2611.26453) and [Hu and Song](https://arxiv.org/abs/2611.36521). [Few DFS exceptions](https://arxiv.org/abs/2611.29660) concerns a restriction on graph structure. This note restricts only the positive length ranges for the single-source problem.

A literature search through 15 December 2026 did not establish priority. This AI-assisted note has had no external peer review.
