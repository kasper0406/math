# Scheduling shortest path updates in phases

15 December 2026 · [Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Lean sweep theorem](lean/GateSweep.lean) · [Implementations](checks/)

A batch can affect a tiny part of a large graph. How can a shortest path algorithm process the changed vertices in the right order without sorting them or scanning all the other vertices?

**Two circular sweeps.** On graphs where every arc advances one integer level, [the algorithm](checks/gate_sweep.py) updates exact distances after $a$ starting-price decreases in worst-case time

$$
O\left(1+a+\sum_{v\ \mathrm{changed}}(1+\deg^+(v))\right).
$$

Preprocessing is linear. So is the work relative to the changed rows in each individual batch. A failed trial doubles the number of buckets. Once the width covers the affected paths and row volume, two sweeps suffice. The same bound holds on a forest with either or both directions present and unequal lengths. On graphs with at most one outgoing arc per vertex, [a separate index](checks/gate_tree.py) uses no restarts and allows cycles.

**General graphs.** Choose a preferred forest and charge one unit to all other arcs. From breadth-first starting prices let $p_v$ count the decreases of the best price at $v$ as the allowed charge increases, including the first finite price. The algorithm runs in $O(m+n+\sum_v(1+\deg^+(v))p_v)$ time, capped by a heap fallback. The automatic version chooses a spanning forest of the initially violated inequalities. It solves the branching examples in one phase, but two chains with competing paths already force quadratic work without the cap.

**Restricted lower bounds.** On [the branching examples](checks/gate_branch.py) limit each vertex to $b$ immediate children in a perfect $2b$-ary tree of height $h$. Other offers wait one phase. For the precise rule on page 9 the optimal mean number of records per leaf falls from $1+h/2$ with fixed choices to $\log_2 h+O(1)$ with adaptive choices. Both results allow complete knowledge of the answers. On [a different family](checks/gate_diamond.py) even a global threshold updated at every tick can require $\Omega(n^{4/3})$ scans under the two-destination rule. Both examples work with positive weights in two factor-two intervals, in symmetric and asymmetric graphs.

The unrestricted linear upper bound and the unrestricted superlinear directed lower bound remain open. The note cites relevant work and makes no priority claim.

## Reproduction

Use the repository's [Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run here with assertions enabled.

~~~sh
python3 -B checks/verify.py
python3 -B checks/gate_sweep_check.py
python3 -B checks/gate_branch.py
python3 -B checks/gate_check.py
python3 -B checks/gate_diamond.py
~~~

Eight Lean modules produce 48 axiom reports. [GateSweep](lean/GateSweep.lean) checks deadlines under the transmission rules and geometric accounting. [GateBranch](lean/GateBranch.lean) checks counting under level balance. [GateLift](lean/GateLift.lean), [GateMass](lean/GateMass.lean) and [GateSteps](lean/GateSteps.lean) address the walk decomposition, packing and phase invariants. [GateRoute](lean/GateRoute.lean) and [GateCount](lean/GateCount.lean) treat projected crossings and the two-clock lower bound. [CycleBase](lean/CycleBase.lean) defines walks. The graph reductions, stochastic estimates, derivation of the execution hypotheses from the algorithms, and RAM analyses remain written arguments.

**Using the update code.** In the checks directory the following example starts from infinite prices. A batch mutates the vector and returns the changed indices. Reuse the index across calls. Edge lengths are nonnegative. Starting prices may decrease or be introduced.

~~~python
from gate_sweep import Forest

index = Forest([0, 1, 1], [[(1, 2), (2, 4)], [(0, 1)], [(0, 3)]])
d = [None] * 3
assert sorted(index.batch(d, [(1, 0)])) == [0, 1, 2]
assert d == [1, 0, 5]
assert index.batch(d, [(2, 3)]) == [2]
assert d == [1, 0, 3]
~~~

The [sweep checks](checks/gate_sweep_check.py) cover 18,000 batches and 1,600 general graph results. The [other checks](checks/gate_check.py) include 18,000 successor batches, 19,683 exhaustive phase comparisons and 2,200 fractional trials. The height-12 binary test counts 28,672 leaf records with a best fixed choice and 20,904 with the marked schedule. Large-height values use combinatorial counts only. No timing comparison is inferred.
