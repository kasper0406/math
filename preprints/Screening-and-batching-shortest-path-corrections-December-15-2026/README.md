# Screening and batching shortest path corrections

15 December 2026 · [Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Forward pass in Lean](lean/RelayOrder.lean) · [Gap bound in Lean](lean/RelayDepth.lean) · [Code](checks/)

When paths from many starts enter a common suffix, how much work can they share? We study exact distances indexed by vertex. All lengths are nonnegative reals accessed by comparison and addition. A missing starting price is infinity.

**General graphs.** From any vector of actual walk costs covering the starts, [keep only possible improvements](checks/relay_screen.py) after the last covered prefix. For a different solver, [freeze the first price](checks/relay_order.py) during a depth-first search, then process rows in reverse finishing order. If $k$ improved vertices have no optimal guarded suffix increasing in the resulting order, the total deterministic time with heap repair is

$$
O(m+n+k\log(2+k)).
$$

The solver needs no advance estimate of $k$. The [order tests](checks/relay_order_check.py) verify the exact number of heap removals against independent tight-path reachability. The solver needs zero removals on a 63,584-vertex example that defeats the two strategies below. On another sparse family this repair rule sorts independent keys.

**One positive range.** Suppose every length belongs to $[a,2a]$ and starts have arbitrary nonnegative prices. [Tree estimates and local waves](checks/relay_lift.py) race the cost of updating changed rows against the cost of locating each group in a shared array. Section 7 bounds the time by linear work plus a sum of the smaller costs. [An explicit family](checks/relay_family.py) forces superlinear work before the cap after any fixed list of the specified preliminary passes. Two auxiliary vertices can make the screen preserve every original arc, even with exact lower estimates.

**Exact batch cost.** On two oppositely directed rails with a fixed return price, require explicit distances after each batch of at most $B$ new positions. The minimum number of changed rail labels for $k$ positions is $k\log_{1+\sqrt B} k+O_B(k)$ for fixed $B$. Section 9 gives a finite formula for every capacity. The [optimal schedule](checks/relay_depth.py) uses a tree with edge costs one and two. With 512 positions it needs 4,619 changes at capacity one and 1,024 at full capacity. A single sweep suffices for the unrestricted final vector.

These results leave the general deterministic linear upper bound and the unrestricted superlinear directed lower bound open. No priority claim is intended.

## Reproduction

Use Python 3.10 or later with assertions enabled and the repository's [pinned Lean project](../../lean/README.md) with Mathlib available. Run from this directory.

~~~sh
python3 -B checks/verify.py
python3 -B checks/relay_check.py
python3 -B checks/relay_order_check.py
python3 -B checks/relay_depth.py
~~~

The verifier compiles nine modules to a temporary directory, audits 40 axiom reports and runs Lean's replay checker. [Screening](lean/RelayScreen.lean) and [the common shift](lean/RelayWrap.lean) use walk semantics from [CycleBase](lean/CycleBase.lean). [The first-visit proof](lean/RelayOrder.lean) assumes the stated search and forward-closure properties. [Guarded union](lean/RelayRace.lean), [cell timing](lean/RelaySlot.lean) and [admission](lean/RelayClock.lean) assume the corresponding delivery and price hypotheses. [The coarse](lean/RelayGaps.lean) and [weighted](lean/RelayDepth.lean) lower bounds begin at gap-splitting traces. Graph constructions, implementation, the matching schedule, probability and runtime arguments are written proofs.

The first Python suite includes 19,683 exhaustive cases, 4,000 fractional and 4,000 mixed cases, 2,000 wrappers, 80 forced fallback calls and 5,040 rail orders. The second includes 19,683 cases with zero weights and 3,000 further fractional trials. The third compares the exact formula with subset dynamic programming over all ordered batches on 150 small instance and capacity combinations. Counts describe these runs only.

## Using the general solver

Run this example in the checks directory. Each arc is a triple giving the tail, head and cost.

~~~python
from relay_order import solve

d, work = solve(4, [(0, 1, 8), (0, 2, 1), (2, 1, 2), (1, 3, 0)],
                [0, None, None, None])
assert d == [0, 3, 1, 3]
assert work.pops == 0
~~~

To rebuild the PDF, run `tectonic -o . build/paper.tex` in this directory.
