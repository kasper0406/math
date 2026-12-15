# Growing shortest-path forests in rounds

15 December 2026 · [Proof note](paper.pdf) · [LaTeX source](build/paper.tex) · [Solver](checks/round_growth.py) · [Adaptive counting in Lean](lean/WaveWork.lean)

What if a solver only had to find one good incoming route at each vertex? This note improves a [previous algorithm](../Shortest-paths-from-competing-offers-December-15-2026/) by combining many tree updates in each round. It also shows how recording exactly when every update became possible can make easy inputs expensive.

## Scope

Use exact distances by vertex, nonnegative real weights, addition and comparison. Include both arcs for an undirected edge. Put $M=m+n$ and write $L_j$ for $j$ iterated logarithms with a constant lower cutoff.

* **Conditional upper bound.** Take upper estimates $U$ on true distances $d$, for example breadth-first discovery followed by a scan on arcs that increase in estimated price. Let $p$ count arcs with $d(x)+w<U(y)$. If they all achieve equality with $d(y)$, the deterministic time is $O(M+pL_3(n))$. More generally page 2 defines a stage count $H$ and proves the bound $O(\min\{M+nL_1(n),(H+1)(M+pL_3(n))\})$. Page 4 gives a sharper bound when most deletions occur in few rounds.
* **Restricted lower bounds.** Recovering the specified first eligibility rounds can require $\Omega(nL_3(n))$ comparisons in either graph type, even at maximum neighbor count six, with $H=0$ at trial entry. The count survives any fixed number of the specified preliminary scans. When the solver chooses how many whole scans to run, $\Omega(n\sqrt{L_3(n)})$ expected work can still be necessary on a different family. Both statements concern an intermediate computation.
* **Escape.** [Selective scans](checks/round_selective.py) recover the same estimates on these examples in total linear time. They can still visit a shared, already correct path quadratically often. The general upper and lower bounds remain open.

## Reproduce

Use the repository's [pinned Lean project](../../lean/README.md) with Mathlib available and Python 3.10 or later. Run here with assertions enabled.

~~~sh
python3 -B checks/verify.py
python3 -B checks/round_check.py
python3 -B checks/round_hard.py
python3 -B checks/round_selective.py
python3 -B checks/round_bounded.py
~~~

The checker compiles eight modules in a temporary directory, checks 32 axiom reports and replays the proofs. [MergePlan](lean/MergePlan.lean) handles exactness from the trial condition. [RoundForest](lean/RoundForest.lean) propagates the forest invariant under round summaries. [RoundCost](lean/RoundCost.lean) checks halving and the rank charge. [RoundScan](lean/RoundScan.lean) handles the selective update equations. [WaveWords](lean/WaveWords.lean) and [WaveWork](lean/WaveWork.lean) use [Trace](lean/Trace.lean) to check decoding and counting given the record and cost hypotheses. The graph constructions, their projection to those hypotheses, the data structures, machine time and randomization remain written arguments.

The main solver checks cover 12,288 small directed instances and 3,200 mixed cases. Another 2,000 tests check all selective updates against complete passes. [The bounded-degree generator](checks/round_bounded.py) tests both directions with 135,167 vertices under the usual cutoff, plus deeper rounds under a forced cutoff. It also checks all eight stopping choices on 21,043 vertices, with 104,100 touched entries against 838,264 for full scans. These are sums of one plus outgoing degree over visited vertices, excluding initialization. They are not timing measurements. To test 128 stopping choices on the same construction run the following from this directory.

~~~sh
cd checks
python3 -B -c 'from round_bounded import mixed; mixed(7, 0, 7, True)'
~~~

Related work includes [selectable heaps](https://arxiv.org/abs/2011.11772), [topological label correction](https://doi.org/10.1016/0893-9659(93)90022-F) and [parallel shortest-path criteria](https://arxiv.org/abs/1903.12085). See the proof note for distinctions. No claim of priority or unrestricted improvement.
