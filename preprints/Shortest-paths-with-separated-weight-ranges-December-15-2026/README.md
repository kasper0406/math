# Shortest paths with separated weight ranges

15 December 2026 · [Proof](paper.pdf) · [LaTeX](build/paper.tex) · [Lean correctness theorem](lean/WindowPaths.lean#L52) · [Lean work bound for walks](lean/WindowVariation.lean#L92) · [Solver](checks/walk_windows.py) · [Reductions](checks/window_reduction.py)

**How many different edge lengths can a linear-time algorithm handle?** All the lengths can be distinct. For instance, take any undirected graph in which each edge has length in $[1,2]$ or in $[X,2X]$. There is no upper bound on $X$. Every vertex may be incident to both ranges. Each vertex may also have an unrelated initial cost of starting there.

## Results

Use exact real addition and comparison with integer indexing. Return distances by vertex. With initial costs $c(x)$ the answer at $v$ is the minimum of $c(x)$ plus the cost of a walk from $x$ to $v$. An absent start or unreachable answer has cost infinity.

* **Undirected.** If the positive lengths are covered by $h$ intervals of the form $[a,2a]$, deterministic worst-case time is $O(n(1+h)+m\log(2+h))$. The solver finds its own groups, allows zero edges and handles arbitrary nonnegative initial costs. This gives linear time for fixed $h$.
* **Directed.** For a single source and two positive ranges, the heaviest arcs can point in arbitrary directions. Take the light arcs to be those at most twice the minimum length. Inside each strongly connected component of the light graph require as many internal arcs entering each vertex as leaving it. There is no restriction on the arcs between those components. The algorithm is deterministic and linear under this condition. Section 5 extends the argument to more groups with suitable directed walks.
* **Reduction in both directions.** Removing the directed balance condition for two positive ranges is equivalent, for linear time, to solving a single strongly connected graph with one positive range and arbitrary initial costs. Bounded breadth-first searches generate subproblems of linear total size. In reverse, add a common offset to all finite initial costs and introduce one extra source. A traversal of tight arcs restores the unshifted answers using only additions and comparisons.

The seeded one-range problem on **arbitrary directed** strongly connected graphs remains open here. A chain of $r$ arcs with $r$ parallel two-arc returns shows why a walk visiting every vertex can require $\Omega(r^2)$ steps on a sparse directed graph. This is a limitation of that technique. No general superlinear lower bound or unrestricted linear algorithm is claimed.

## Why the walk helps

A new arrival might seem to need a search through a long array of time intervals. Traverse a block of a closed walk instead. Each forward step gives an upper bound for the next arrival. Lowering a proposed cost to this bound preserves every exact arrival. The pointer locating intervals can move back and forth, but its cumulative forward movement is linear in the block length. Its total retreat costs at most as much.

The proof also controls how often a block can be needed. Along a directed closed walk the increase in true distance on any step is bounded by the edge length. Total decrease equals total increase. This pays for all rescans, even with arbitrarily large individual drops. Section 6 gives the explicit bound of $50L$ visits for $L$ walk positions.

## What is verified

| Evidence | Scope |
|---|---|
| [WindowBase](lean/WindowBase.lean), [WindowCut](lean/WindowCut.lean) | Tight walks, interval restriction, transfers between successive times or components, preservation of exact offers. |
| [WindowExecution](lean/WindowExecution.lean), [WindowPaths](lean/WindowPaths.lean) | Every semantic execution satisfying the interface computes the minimum walk costs on the reachable part, assuming attained minima. |
| [WindowVariation](lean/WindowVariation.lean) | Variation on permutations, interval counts, return counts and the total walk bound given the stated block hypotheses. |
| [WindowZone](lean/WindowZone.lean) | Radius, at most 14 searches per vertex from the interval hypotheses, and the common shift identity. |
| Paper | Production of the semantic trace, horizon, routing, concrete data structures, end-to-end running time and reductions. |
| [Tests](checks/windows_check.py) | 46,875 exhaustive four-vertex graph and seed combinations, 6,000 randomized seeded cases, 1,500 cases with one-way heaviest arcs, 2,000 with directed links between light components and 5,000 reduction checks. Separate stress cases include a gap above $10^{115}$ and arbitrary offsets. |

The tests use independent Bellman–Ford computations, including as the oracle in the two conditional reductions. They give no evidence of a linear running time for that oracle. The Python solver uses dictionaries for convenience. The RAM analysis uses indexed scratch arrays. The program itself is outside Lean.

## Reproduce

From the repository root with [the pinned Lean and Mathlib](../../lean/README.md) prepared and Python 3.10 or later, run

~~~sh
cd preprints/Shortest-paths-with-separated-weight-ranges-December-15-2026
python3 checks/verify.py
python3 -B checks/windows_check.py
~~~

The checker compiles six modules in isolation, audits 26 axiom reports and uses Lean's checker to replay them. Only propositional extensionality, classical choice and quotient soundness are allowed.

From the checks directory, try a one-way light cycle with a long exit to a fourth vertex. A missing seed or distance is represented by `None`. Use `strict=True` to forbid heap fallback.

~~~python
from walk_windows import solve

edges = [(0, 1, 2), (1, 2, 1), (2, 0, 1), (2, 3, 10**80)]
distances, work = solve(4, edges, undirected=False, strict=True, audit=True)
assert distances == [0, 2, 3, 10**80 + 3]
assert not work.heap
~~~

## Prior work

[Pettie and Ramachandran](https://web.eecs.umich.edu/~pettie/papers/undsp.pdf) develop undirected component hierarchies. [Orlin et al.](https://www.cse.psu.edu/~kxm85/papers/kSSSP-JDA09.pdf) and [Koutis, Miller and Peng, Corollary 5.3](https://arxiv.org/pdf/1102.4842#page=12) study few distinct lengths. A fixed number of ranges permits arbitrarily many distinct lengths. The [local clock approach](../Local-clocks-for-shortest-paths-December-15-2026/) controls incident ratios at individual vertices. This note allows unbounded incident ratios even at every vertex.

For unrestricted inputs see [Liu](https://hexagonmath.org/2612.00310v1) and [Grishin and Zabokritskiy](https://arxiv.org/abs/2611.26453). Our search did not establish priority. This AI-assisted note has had no external peer review.
