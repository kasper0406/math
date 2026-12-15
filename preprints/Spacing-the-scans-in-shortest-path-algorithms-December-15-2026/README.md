# Spacing the scans in shortest path algorithms

15 December 2026 · [Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Lean deadline theorem](lean/DelayRows.lean) · [Reference implementations](checks/)

When a distance estimate improves, the [solver](checks/delayed_rows.py) schedules a scan of all outgoing arcs. Further improvements before that scan share the appointment. Each vertex has a release time and a minimum interval between scans. The initial simultaneous pass is separate. All scheduling uses integer indices. Real edge costs are compared and added.

**What is proved.** For arbitrary directed and undirected graphs, using periods of one plus the outdegree gives exact distances in time $O(m+n+\sum_v L_v)$. Here $L_v$ measures lateness along a shortest path from an initially correct vertex. The algorithm never needs the true distances to schedule its work. A cap and heap fallback also give $O(m+n\log(2+n))$. An increasing forecast along suitable shortest paths suffices for linear work.

**What fails.** On two [paired ladders](checks/delayed_pair.py) that differ by just two directed weights or four undirected weights, suppose the first release times may differ at up to $p$ vertices. Allow separate period vectors with linear total mass. The optimal worst-case number of ordinary scans for the uncapped rule on this pair is

$$
\Theta\left(n\log^2\left(2+\frac{n}{p+1}\right)\right).
$$

The lower bound holds in worst-input expectation if the change budget holds for every draw of shared coins. The proof uses windows in which a row must send some improvement. Across a chain their width depends on the largest period along the chain, even if a newer value replaces the original report.

A [second pair](checks/delayed_remote.py) hides the changed edges at linear hop distance from the rails. Any release rule using the full topology, the initial breadth-first prices and weights within sublinear hop radius has worst-case cost at least $\Omega(n\log^2 n)$ on this pair. Bounded periods force quadratic scans. A [linear-time forecast](checks/delayed_forecast.py) escapes the original pair. A third construction defeats the specified forecasts by giving every rail vertex a small early improvement.

**What remains open.** Neither a universal linear upper bound nor an unrestricted superlinear directed lower bound follows. The lower bounds require the specified uncapped scan rule. See [Eppstein](https://arxiv.org/abs/2305.09230) on nonadaptive relaxation and [Atalig et al.](https://arxiv.org/abs/2411.06546) on restricted queries with general weights. No priority claim.

## Reproduction

Use the repository's [Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run here with assertions enabled.

~~~sh
python3 -B checks/verify.py
python3 -B checks/delayed_check.py
python3 -B checks/delayed_ladder.py
python3 -B checks/delayed_pair.py
python3 -B checks/delayed_remote.py
~~~

Five modules produce 32 axiom reports. [DelayRows](lean/DelayRows.lean) proves transmission deadlines, final prices and work implications under semantic hypotheses. [DelayRail](lean/DelayRail.lean) checks propagation across an interval, [DelayScale](lean/DelayScale.lean) checks distinct dates, an injection into scan events and the accounting inequalities, and [DelayMatch](lean/DelayMatch.lean) checks path and upper-bound arithmetic. [CycleBase](lean/CycleBase.lean) provides the underlying definitions. Constructing traces from code, the graph reductions, the full assembly of the counting and matching arguments, the averaging step and machine costs remain written proofs.

Tests include 39,366 exhaustive three-vertex cases, 2,400 varied trials, 120 single-ladder schedules, 150 paired schedules and 60 schedules with the varying edges far from the rails. On the directed pair with 512 positions per rail, the group schedule in Theorem 3 gives 26,100 receiver scans with no release changes, 2,303 with 126 changes and 513 with 1,022. On a different directed input of that size, trying only the cheapest improved head reduces total ordinary scans from 133,875 to 2,048. A triangle at the source cancels that improvement. These are counts on the stated instances. No wall-time comparison is inferred.
