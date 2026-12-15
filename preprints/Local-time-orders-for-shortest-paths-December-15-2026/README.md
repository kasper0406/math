# Local time orders for shortest paths

15 December 2026 · [Proof note](paper.pdf) · [LaTeX source](build/paper.tex) · [Drift theorem in Lean](lean/TimeShift.lean) · [Reference implementations](checks/)

An estimate can have enormous absolute error and still tell us enough about the order in which to relax edges. Here is a sufficient condition for that to work. All returned distances are exact. The time guarantees depend on the input.

## One endpoint per arc

Let $p$ be any real predictions and $d$ the true distances. Take a shortest path and select one endpoint $v_i$ of each arc of cost $w_i$. Write $e_i=p(v_i)-d(v_i)$. A sufficient condition along this path is

$$
e_i-e_j\le b(w_i+w_j)\qquad(i\le j).
$$

The [edge algorithm](checks/time_arcs.py) works without being told which endpoints, shortest paths or errors satisfy the condition. It tries a short list of times around both forecasts and respects their order locally at shared vertices. With bounded degree and a constant $b$, one sweep takes linear time. It is exact if every vertex has such a path from an initially correct vertex. Boundedly many exceptional arcs per selected path also give linear time, with additional sweeps. Breadth-first discovery costs are the default forecasts. Page 2 describes contraction of zero components and the precise path condition.

The [shared-grid algorithm](checks/time_grid.py) gives a different linear-time condition for arbitrary degree. Each vertex gets one local scale and a short list of times, shared by all its incoming arcs. Page 4 gives the condition. Both solvers check their output and switch to exact repair at a work cap. The default width search doubles the number of proposed offsets. Use a fixed integer width to reuse a schedule across repeated sweeps.

## A separate forest construction

[Permanent parents](checks/origin_growth.py) group surviving strict improvements by their tree roots. [Bounded searches](checks/origin_order.py) identify which launches need a particular relative order. On one family, 4,096 outstanding offers have 64 origins and require no sorted cleanup. Neither solver proves a general linear upper bound or a general superlinear lower bound.

## Reproduce

Use the repository's [Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run here with assertions enabled.

~~~sh
python3 -B checks/verify.py
python3 -B checks/time_check.py
python3 -B checks/time_stress.py
~~~

The standalone replay checks seven Lean modules with 31 axiom reports. [TimeCover](lean/TimeCover.lean) covers the time intervals, [TimeRoute](lean/TimeRoute.lean) handles paths and exceptions, and [TimeShift](lean/TimeShift.lean) proves the drift result and the ordered-offset criterion. [TimeGrid](lean/TimeGrid.lean) checks the zero-offset shared-grid result under table inequalities. [TimeRoots](lean/TimeRoots.lean) checks the local order argument and sufficient final conditions for the [iteration theorem](lean/MergePlan.lean). Constructing these executions in the machine model, the time bounds and the example families remain written arguments or tests.

The [cross-checks](checks/time_check.py) cover 12,288 small directed instances and 2,200 mixed cases with an independent shortest-path oracle. [Stress tests](checks/time_stress.py) include a 2,047-vertex example with alternating errors solved in one sweep even after adding a drift larger than $10^{40}$ beyond position zero. A 511-vertex example requires 42 sweeps at fixed width one with the cap disabled. The forest method takes two trials there. These are counts on explicit examples, without a wall-time claim.

For prior work see [Brunelli and Viennot on temporal walks](https://arxiv.org/abs/2211.12136), [Polak and Schmidt on forecasts for all-pairs paths](https://arxiv.org/abs/2607.00857), and [Goldberg and Radzik on topological label correction](https://doi.org/10.1016/0893-9659(93)90022-F). No priority claim.
