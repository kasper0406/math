# Shortest paths from competing offers

15 December 2026 · [Proof note](paper.pdf) · [LaTeX source](build/paper.tex) · [Reference solver](checks/merge_repair.py) · [Lean iteration theorem](lean/MergePlan.lean#L84)

An estimate can improve long before it becomes exact. A provisional solution in this note has a useful local property. If a route into a vertex still beats its label, a second incoming route must already support that label below the starting estimate. Both offers use the same final vector. This gives a guarantee for whole paths, including arbitrarily many ties.

## Bound

Take nonnegative real weights accessed by addition and comparison. Include both arcs for an undirected edge. A breadth-first traversal supplies upper estimates $U$ on true distances $d$. Contract strongly connected components of zero arcs. Let $p$ count arcs $(x,y,w)$ with $d(x)+w<U(y)$. The solver receives neither the distances nor a list of these arcs.

If **every such arc is tight**, a single uncapped trial suffices. This includes the case of at most one competitive incoming arc per vertex. More generally the schedule $H$ on page 2 bounds how many successive disagreements can require another trial. For $M=m+n$ the deterministic time bound is

$$
O\left(\min\{ M+n\log(n+2),\ (H+1)(M+p\log\log(n+4))\}\right).
$$

For bounded $H$ this gives linear time when $p\log\log(n+4)=O(M)$. The algorithm checks its answer and falls back on exact repair if needed. No general linear bound or general superlinear lower bound follows.

## Reproduce

Use the repository's [pinned Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run from this directory without Python optimization.

```sh
python3 -B checks/verify.py
python3 -B checks/merge_check.py
python3 -B checks/merge_stress.py
```

All four Lean modules compile in a temporary directory. The checker verifies 22 axiom reports and replays the modules. [MergePlan](lean/MergePlan.lean) covers the schedule, trial iteration, the all-tight case and checking optimality. [MergeWaves](lean/MergeWaves.lean) proves the local condition from the smaller graph's execution properties and the selected trees. [MergeWitness](lean/MergeWitness.lean) checks upper bounds from reduced walks, accepted label corrections and the final scan condition. Constructing those executions, the heap algorithms, runtime, zero-component reduction and stopping budget are paper proofs. Lean does not execute Python.

The Python checks compare both provisional and final results against an independent oracle on 12,288 small directed instances and 3,200 randomized inputs. A tied example with 1,025 layers and 4,096 wrong estimates takes one trial. A second family needs 65 trials for 64 shortcuts under the basic procedure. A local correction and a scan in expansion order solve those examples in one trial. Adding a misleading earlier route can exhaust the extra scan. See [the stress test](checks/merge_stress.py) for the exact graph generators. These are counts of operations and passes on explicit inputs, with no speedup claim.

From the checks directory call `merge_repair.solve(n, edges, seeds)`. Use zero-based IDs, arc triples and a list of starts, with `None` for absent costs. Use exact integers or fractions. Optional `upper` entries are extra starting costs. Known walk lengths preserve the original answers. The return value contains indexed distances, per-trial counts and a count of final repair deletions. The default work cap is active unless `passes` is set explicitly.

Compare [Hybrid Bellman–Ford–Dijkstra](https://www.sciencedirect.com/science/article/pii/S1570866717300011), [Kainer and Träff](https://arxiv.org/abs/1903.12085) on settlement, [Polak and Schmidt](https://arxiv.org/abs/2607.00857) on all-pairs predictions and [Grishin and Zabokritskiy](https://arxiv.org/abs/2611.29660) on DFS exceptions. [The previous forest note](../Shortest-paths-with-few-improving-exits-December-15-2026/) charges improving exits. This note uses competition at the receiving vertex. No priority claim or external review.
