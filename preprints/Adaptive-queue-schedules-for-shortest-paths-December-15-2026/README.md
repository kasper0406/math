# Adaptive queue schedules for shortest paths

15 December 2026 · [Six-page proof](paper.pdf) · [LaTeX source](build/paper.tex) · [Lean theorem](lean/QueueZig.lean#L88) · [Replay](checks/verify.py)

**How much does it cost to stay near the minimum?** Suppose every step may take either the oldest waiting vertex or any vertex with fewer than $K$ strictly cheaper waiting vertices. The choice can change after every scan. On sparse directed and undirected graphs this rule requires $\Omega(n\log(n/K))$ worst-input expected work, even for randomized exact algorithms with no sorting in the output.

For instance, allowing $K=\sqrt n$ still gives a sorting-scale lower bound. Allowing $K=n/\log n$ gives $\Omega(n\log\log n)$. The proof counts comparisons and actual label changes. It places no restrictions on how clever a choice an algorithm makes within its allowed set.

### Model and result

The source starts pending at zero. Other labels start at infinity. Each scan removes one pending vertex and relaxes all outgoing edges. Strict improvements append absent vertices to the queue and preserve the position of waiting vertices. There is one label and at most one waiting record per vertex. A tie changes nothing. The output must be the current label array. Control can depend on opaque real weights through arbitrary ternary comparisons, including relaxation outcomes. Count all comparisons $C$ and strict label improvements $W$.

For arbitrary choices of pending vertices, count a scan in $J$ if it skips the oldest record and passes over at least $K$ strictly cheaper records. Count it in $J_*$ if it also improves a waiting label. For $h\ge1$, $K=2^t$, set $r=16\cdot 2^{8h}K$, $n=1+2r(2h+1)$ and $B=rh^2/512$. For every randomized scheduler there is a fixed input with positive integer lengths on which, with probability at least $3/4$, the algorithm fails or the indicated inequality holds.

| Family | Cost on the hard input |
|---|---|
| Strongly connected directed, $3r(2h+1)$ arcs | $C+W+hJ_*>B$ |
| Connected undirected, $r(6h+2)$ edges | $C+W+2h(h+1)J>B/2$ |

Taking $h$ to be a sufficiently large constant depending on a proposed linear work bound gives a useful necessary condition. On some inputs a linear-time exact scheduler must pass over $\Omega(n)$ cheaper vertices on $\Omega(n)$ non-FIFO scans. For the directed example these scans also overwrite waiting labels. The constants in this statement can be very small.

**Why this leaves general SSSP open.** Each row receives tentative labels in reverse order. Scanning all relays and then the rows in forward order takes linear work. It skips inexpensive vertices in other rows to improve a waiting successor before that successor can propagate an error. An algorithm using different insertion rules, duplicate queue records, or auxiliary labels as its output is outside the stated queue discipline. A general linear solver could also guide a linear scan pass along tight edges.

### What Lean checks

| Source | Checked statement |
|---|---|
| [QueueChain](lean/QueueChain.lean) | Invariants of the pending set and label gaps, preservation of the order of adjacent waiting records, and the FIFO implication. |
| [QueueCharge](lean/QueueCharge.lean) | A potential bounds the number of large permutation digits in a row. |
| [QueueCount](lean/QueueCount.lean) | Injectivity of the permutation code, the late-row bound and the count per mask. |
| [QueueSchedule](lean/QueueSchedule.lean) | A scan sequence determines orders of advances. Counting one cheaper representative per row suffices. |
| [QueueTransfer](lean/QueueTransfer.lean) | Directed walk distances and strict updates, node count, delayed offers and comparison of fees. |
| [QueueWorst](lean/QueueWorst.lean#L169) | The parameter bounds and a common hard input for a finite multiset of ternary trees with normalized scripts at the leaves. |
| [QueueZig](lean/QueueZig.lean#L88) | Undirected walk distances on the same weights and the counting bound with room to complete $K$ rows separately. |

The trees in Lean produce normalized sequences of relay and cell events. The physical queue projections in sections 2 and 5–6, translating computation into a tree, asymptotics, and the extension from finite multisets to arbitrary random seeds are paper arguments. In particular the undirected projection must address premature reverse relaxations. The checks below exercise this bridge on small examples. There is no end-to-end formal machine-time lower bound here.

### Reproduce

From the repository root with [Lean 4.34.1 and the pinned Mathlib](../../lean/README.md) prepared, run

~~~sh
cd preprints/Adaptive-queue-schedules-for-shortest-paths-December-15-2026
python3 checks/verify.py
python3 -B checks/queue_check.py
python3 -B checks/queue_relay.py
python3 -B checks/queue_undirected.py
~~~

The first command builds the seven modules in a fresh temporary directory, audits 37 axiom reports and replays all modules with Lean's checker. Allowed axioms are propositional extensionality, classical choice and quotient soundness.

* [Direct offers](checks/queue_check.py) checks a simpler variant with local FIFO or top-$K$ choices on 72 small instances.
* [Directed delayed offers](checks/queue_relay.py) explores 15,750 distinct states over six cases with unrestricted choices. Nine larger policy runs check FIFO, minimum and an explicit forward scan order.
* [Undirected delayed offers](checks/queue_undirected.py) explores 110,908 distinct states over eight cases, allowing both orders of insertion when two new vertices become pending. It checks 225 seeded schedules and 600 unrestricted projections. The latter needed 1,117 additional discarded rows across the runs.

Counts of complete schedules use dynamic programming and include repeated choices across parameter settings. They are separate from the asymptotic proof.

### Prior work

[Atalig et al.](https://doi.org/10.4230/LIPIcs.ISAAC.2024.8) obtain a lower bound with nonnegative symmetric weights using only edge queries, and allow additional types of queries with negative weights. [Haeupler et al.](https://arxiv.org/abs/2311.11793) address the distance ordering problem. [Bertsekas](https://web.mit.edu/dimitrib/www/SLF.pdf) studies small-label-first insertion, which can move a record to the front. [Alistarh et al.](https://mc.uwaterloo.ca/pubs/relaxed_sched/p377-alistarh.pdf) use rank and fairness in relaxed scheduling. [Berglöf and Berg](https://odr.chalmers.se/items/72cbd8e5-8bc9-4155-8fc6-0cd0d606f0bd) study work efficiency experimentally in parallel label-correcting SSSP.

A search through 15 December 2026 did not locate the same adaptive FIFO or top-$K$ theorem. This AI-assisted note is offered for review without a priority claim or external peer review.
