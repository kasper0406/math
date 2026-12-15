# Local clocks for shortest paths

15 December 2026 · [Six-page proof](paper.pdf) · [LaTeX source](build/paper.tex) · [Lean correctness theorem](lean/ClockFront.lean#L151) · [Lean accounting theorem](lean/ClockCredit.lean#L104) · [Reference solver](checks/clocks.py)

**Exact shortest paths are linear-time on graphs whose edge lengths can vary exponentially across the network, provided lengths incident to each vertex stay within a fixed factor.** The algorithm also permits arbitrary nonnegative lengths on arcs entering a small set of vertices. It works for directed graphs and for both orientations of each undirected edge.

## Statement

Let $k$ be the smallest number of vertices that can be selected so that, ignoring arcs **entering** selected vertices, all remaining lengths are positive and the largest and smallest remaining lengths incident to *each* vertex differ by a factor of at most two. Include both incoming and outgoing arcs at the vertex, even if it is itself selected. Isolated vertices impose no condition. The omission is only for measuring $k$. Shortest paths use every original arc.

The algorithm needs only the graph and source. It computes distances indexed by vertex in deterministic worst-case time

$$
O(m+n+k\log(k+1))
$$

and linear space in the comparison-addition model. Thus $k=O((m+n)/\log(n+2))$ suffices for linear time. The bound also holds with the number of arbitrary exceptional arcs in place of $k$ if the remaining graph satisfies the factor-two condition. Each such arc can be covered by selecting its head.

**Limitation.** With linearly many disjoint pairs of conflicting arcs, $k$ can be linear. The bound then has a sorting term. There is no general superlinear lower bound or unrestricted linear algorithm here. Section 7 also gives a bound for a supplied exceptional set and arbitrary positive local ratios on the remaining arcs.

## Why this works

* Selection groups incident edges by head. A zero or an excessive ratio inside one group forces its head. Pairing conflicting groups on opposite sides of a median gives disjoint witnesses. We find at most $2k$ heap vertices in linear time while allowing a factor of eight on the remaining edges.
* Each ordinary waiting label lives in one list at a local scale. Lists have deadlines ordered by scale. The smallest deadline and the heap minimum give a lower bound on unsettled distances. A vertex can finish early when its label is close enough to that bound compared with the least possible final edge. Only a prefix of lists needs refreshing.
* Each inspection advances a deadline by at least half the list's width. A waiting record moves only to finer levels and starts within eleven widths of its deadline. This bounds total inspections. The exceptions use a Fibonacci heap and only their first access to the scale list may require a search from the root of a $(2,4)$-tree.

For example, the check constructs a directed ladder with 2,050 vertices, edges of lengths $1$ through $2^{1024}$ in powers of two, and a return route along the other side. Its local ratio is two. The run uses 10,752 label inspections, 6,147 clock ticks and no heap extractions. These are operation counts on one test family.

## Verified scope

| File | Checked in Lean |
|---|---|
| [ClockBound](lean/ClockBound.lean) | Deadline order, prefix refresh, separation from tentative keys and local insertion and deletion rules. |
| [ClockCredit](lean/ClockCredit.lean) | An integer potential bounds the sum of inspections and rank drops along any trace satisfying the stated transition rules. |
| [ClockFront](lean/ClockFront.lean) | Every completed semantic batch execution returns each reachable vertex at its exact distance. This includes heap keys and ties at zero. |
| [ClockPlace](lean/ClockPlace.lean) | Placement by descent, first-offer window, refresh with an earlier heap event and charges at unchanged levels. |
| [ClockSelection](lean/ClockSelection.lean) | Median partner counts, surviving weight bounds and the factor-two cardinality guarantee from disjoint conflict witnesses. |

The paper proves how the concrete algorithm meets these hypotheses, how to build the scale table, when the search terminates and the total RAM cost. The Python program, queue data structures, and the complete complexity theorem have no end-to-end Lean certificate. The arithmetic in the proof treats a comparison or addition on a real as one operation. Use exact integers or rationals to run the reference checks. Python runtime also depends on operand size.

## Replay

From the repository root with [Lean 4.34.1 and the pinned Mathlib](../../lean/README.md) prepared, run

~~~sh
cd preprints/Local-clocks-for-shortest-paths-December-15-2026
python3 checks/verify.py
python3 -B checks/clocks_check.py
~~~

The first command compiles five local modules in isolation, audits 25 axiom reports and replays the proofs. Only propositional extensionality, classical choice and quotient soundness are allowed.

[The tests](checks/clocks_check.py) compare the solver with Dijkstra on 46,875 exhaustive graph/source combinations and 6,000 seeded runs. They check the selection factor against brute force on every three-vertex instance and 500 seeded graphs. Stress cases include zero cycles, large gaps between components, migration through 700 levels and a high-degree star. The tests of [both queue implementations](checks/clock_queues.py) use 120,000 mixed operations followed by drains. The clock solver reads no weight bits. Integer indices are separate from length arithmetic.

To use the solver from the checks directory, supply an adjacency list of pairs of destination and length.

~~~python
from clocks import hybrid

distances, order, work = hybrid([[(1, 7), (2, 1)], [(2, 0)], [(1, 2)], []])
assert distances == [0, 3, 1, None]
~~~

## Prior work

The static incoming criterion of Crauser et al., described by [Kainer and Träff](https://arxiv.org/abs/1903.12085), already lets a label finish early using a bound on incoming lengths. [Pettie and Ramachandran](https://www.cs.utexas.edu/~vlr/papers/sicomp04.pdf) study undirected graphs with a global spread parameter. [Saunders and Takaoka](https://ir.canterbury.ac.nz/bitstream/10092/14775/1/tcs.pdf) give parameterized bounds for nearly acyclic graphs. Our condition concerns weights and is compatible with many cycles. The implementation uses standard [deterministic selection](https://doi.org/10.1145/800152.804904), [Fibonacci heaps](https://www.cl.cam.ac.uk/teaching/1011/AlgorithII/1987-FredmanTar-fibonacci.pdf) and [balanced trees with fingers](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/Huddleston-Mehlhorn-ActaInformatica.pdf).

A search through 15 December 2026 did not locate the same bound in terms of local incident length ratios and exceptional heads. This AI-assisted note makes no priority claim and has had no external peer review.
