# Scheduling exits in shortest path algorithms

15 December 2026 · [Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Lean execution theorem](lean/RegionTrace.lean) · [Reference implementations](checks/)

A **region** has a graph on which we can solve local distances with arbitrary starting costs. Every arc handled separately is called an exit, including any such arc leading back into the same region. The [algorithm](checks/region_exit.py) uses the cheapest possible cost of taking an exit as the region's priority. It computes this cost with a reverse local solve. When the region wins, a forward solve tells us which tails can already send all their offers. Each reachable exit is sent once.

## What we can prove

For a reachable tail $x$ let $b(x)$ be its cheapest exit weight and $d(x)$ its true distance. In each region $R$ let $P_R$ be the maximum number of distinct tails that can be listed with $d(x_i)+b(x_i)\le d(x_{i+1})$. With $q$ regions and cost $C_R$ per local solve including one scan, the deterministic bound is

$$
O\left(m+n+\sum_R (1+P_R)C_R+\log(2+q)\sum_R P_R\right).
$$

The algorithm receives no packing data. The bound gives linear time, for example, if each region has linear local solves, its internal directed diameter is below its minimum exit weight, and $q\log(2+q)=O(m+n)$. The [local solver](checks/walk_align.py) handles a positive factor-two interval with arbitrary starts. Its overhead on a strongly connected component of size $s$ is one logarithmic search per circuit after joining overlapping cycles. Eulerian components and components of directed girth at least $\log(2+s)$ have linear cost.

For one region the [reachable-subgraph refinement](checks/region_live.py) removes settled vertices and limits the next solve to vertices reachable from pending entries. Page 6 bounds repeated work by a separate interval packing for each vertex. The local graph may be any DAG with arbitrary nonnegative lengths. Alternatively supply a local solver for the induced graphs.

## Limit and escape

A global list of visits assigning every exit tail to a time in $[d(x),d(x)+b(x)]$ can require $\Omega(n\log n)$ comparisons even on bounded-degree graphs. This holds for weight-dependent choices of regions and local arcs if each local path uses a bounded number of factor-two intervals. [Shifting the costs](checks/region_shift.py) by a verified potential changes the intervals and circumvents the example. The comparison bound applies to the specified intermediate output. The general upper and lower bounds remain open.

| Reproducible example | Observation |
|---|---|
| 511 vertices, descending costs on spokes | One region visit, or two with an extra fee of $10^{40}$ |
| 64 cycles of 64 vertices each | One visit per region in both graph types |
| 64 data arms plus markers and fillers | 194 visits with the first scale local, three after shifting |
| One dead end per arm | The simple shift needs 194 visits. The checked quotient shift uses four |
| 512 vertices on an asymmetric path | Same 511 visits, local input volume falls from 1,046,529 to 1,023 |
| 512 vertices in a directed star with returns | The refined algorithm still visits 130,817 local vertex records |

Volume counts vertices and their local outgoing arcs, including records that lead to retired vertices. These counts give no wall-time comparison. The implementations leave off any global fallback cap.

## Verification

Use the repository's [Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run here with assertions enabled.

~~~sh
python3 -B checks/verify.py
python3 -B checks/walk_check.py
python3 -B checks/region_check.py
python3 -B checks/region_stress.py
python3 -B checks/region_live_check.py
~~~

Ten modules produce 46 axiom reports. [RegionBase](lean/RegionBase.lean), [RegionKey](lean/RegionKey.lean), [RegionStep](lean/RegionStep.lean) and [RegionTrace](lean/RegionTrace.lean) cover first unsent exits, the key identity, updates, witness separation, distinctness and the final answers on semantic executions. [RegionLive](lean/RegionLive.lean) covers deletion under the saved-offer invariant. [CycleBase](lean/CycleBase.lean) and [CycleSchedule](lean/CycleSchedule.lean) check the restart argument and pointer inequalities. [VisitWords](lean/VisitWords.lean) checks marker decoding and the ternary count for the specified traces. Construction of traces from inputs, finite implementation, timing bounds, the reweighting argument and averaging over random coins remain written proofs.

Tests include 19,683 three-vertex cases for the walk solver, 36,864 for the region solver, 1,300 fractional and two-range trials, 2,300 region trials, 512 marker decodings and 1,600 tests of the per-vertex charge against a heap distance oracle.

See [Kainer and Träff](https://arxiv.org/abs/1903.12085) for the outgoing-edge criteria of Crauser and coauthors, [Henzinger and coauthors](https://theory.stanford.edu/~virgi/cs267/papers/planar-sssp.pdf) for region queues in planar graphs, and [Haeupler and coauthors](https://arxiv.org/abs/2311.11793) on distance ordering. No priority claim.
