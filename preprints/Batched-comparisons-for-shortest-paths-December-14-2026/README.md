# Batched comparisons for shortest paths

14 December 2026 · [Five-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Lean theorem](lean/BatchedWorst.lean#L74) · [Replay](checks/verify.py)

**On one 512-edge graph, an exact distance needs at least $2^{128}$ comparisons if all questions must be asked at once. Two batches suffice with 129 comparisons.** This remains true for positive real weights arbitrarily close to one, with their full strict order given in advance. It works for a directed acyclic graph and for the same graph with undirected edges.

### What changes between batches

Within a batch the algorithm chooses arbitrary affine forms in the edge lengths and receives their signs simultaneously. Later batches can depend on all earlier results. The output at each leaf is affine. This includes comparisons between sums and allows arbitrary real coefficients, offsets and three-way branching. The measure counts feedback rounds and individual comparisons. Machine time for parallel addition, indexing and communication is outside the round measure.

In the example two chains compete. Each chain has 64 stages, each offering two alternative paths of two edges each. The two-batch algorithm compares alternatives at all 128 stages, then compares the two winning chain totals. In a single batch one can compare every candidate total from one chain to every candidate total from the other, plus the 128 stage comparisons. That upper bound exceeds the proved one-batch lower bound by only 128 comparisons.

### Finite theorem

For every integer $b\ge 1$ and $r\ge 0$, there is a simple graph with $m=4(2b)^r$ edges. For any finite probability distribution over algorithms using at most $r$ batches, one common input satisfies

$$
\mathbb E[\text{comparisons}]+2\cdot 4^b\Pr[\text{wrong terminal distance}]\ \ge\ 4^b.
$$

The distribution may depend on the topology and the fixed weight order. The algorithm can ask different numbers of questions at different nodes. At per-input error at most $1/3$, the worst-input expected comparison count is at least $4^b/3$. Extracting a single terminal coordinate gives the same lower bound for indexed single-source output.

The key is to allow every chain its own pattern of winning branches while all the winning chain totals coincide. A nonzero affine comparison vanishing on this entire subspace fixes at least two full branch patterns. It can cover at most a $4^{-b}$ fraction of the choices. Off the remaining comparison hyperplanes, the algorithm sees one fixed transcript on an affine copy of the preceding, smaller distance problem. A common shift of all its input costs adds a known constant to the answer.

### Scope and proof status

| Result | Evidence |
|---|---|
| A graph, strict order and one common hard input for a weighted finite family of algorithms | [Batches.graph_tradeoff](lean/BatchedWorst.lean#L74), checked in Lean. The quantified algorithms are actual decision trees. The lower bound charges their executed comparisons and errors. |
| Directed and undirected distance | [BatchedWalks](lean/BatchedWalks.lean) checks a realizing forward walk and a lower bound for every allowed walk. [BatchedWorst](lean/BatchedWorst.lean) includes the simple graph and the weight promises. |
| Elimination of one batch | [Batched](lean/Batched.lean) checks the active rows and the common affine restriction. [BatchedRounds](lean/BatchedRounds.lean) proves the counting, averaging and recursion. |
| Sharp growth for bounded treewidth | On paper, after removing unused isolated vertices the hard graph is two-terminal series-parallel. Taking $b=r^2$ forces $\Omega(\log n/\log\log n)$ batches with polynomial expected work on a sequence of sizes. A supplied linear-size binary tree decomposition of constant width gives an upper bound of that order with linear additions and comparisons for all labels. For a fixed number $r\ge1$ of batches, the terminal bound is $2^{\Theta(n^{1/r})}$ in the worst case along this sequence. |
| General sequential shortest paths | Open here. One extra batch already gives linear work for the hard terminal instance. The construction imposes no superlinear lower bound on algorithms allowed unlimited feedback. |

The full lower bound in Lean uses finite support. The paper explains the supremum version for countable mixtures and a truncation consequence. The upper algorithm uses exhaustive local enumeration, with potentially large constants.

### Reproduce

From the repository root with [Lean 4.34.1 and the pinned Mathlib](../../lean/README.md) prepared, run

~~~sh
python3 preprints/Batched-comparisons-for-shortest-paths-December-14-2026/checks/verify.py
python3 preprints/Batched-comparisons-for-shortest-paths-December-14-2026/checks/batched_check.py
python3 -B preprints/Batched-comparisons-for-shortest-paths-December-14-2026/checks/batched_upper.py
~~~

The first command compiles four local modules into an empty temporary directory, audits 22 axiom reports and replays the compiled proofs with Lean's checker. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

The second checks 240 exact graph distances against Dijkstra, 6,560 nonzero coefficient patterns in a small kernel test and 504 affine sections. The third compares 720 all-label contraction runs with Dijkstra on chains, binary trees and irregular trees of bags, including zero lengths and missing paths. These are value and structure tests. Each minimum denotes simultaneous pair comparisons in the proof. The code does not benchmark parallel time or enumerate $2^{128}$ queries.

### Earlier work

[Mulmuley and Shah](https://people.cs.uchicago.edu/~pradyut/papers/JCSS-path.pdf) proved a logarithmic lower bound for general shortest paths on a PRAM without bit operations. [Gajjar and Radhakrishnan](https://arxiv.org/abs/1811.05115) give planar graphs of high parametric complexity. On the two-terminal networks here any one-dimensional affine restriction of the forward terminal distance has at most $m$ pieces, as explained in the note.

[Sen](https://www.cse.iitd.ac.in/~ssen/journals/tcs.pdf) studies parallel algebraic decision trees. [Miller and Reif](https://www.cs.cmu.edu/~glmiller/Publications/Papers/MR1-89.pdf) developed tree contraction. [Chaudhuri and Zaroliagis](https://pure.mpg.de/view/item_1331374) give parallel algorithms for small treewidth digraphs. [Karczmarz, Nadara and Sokołowski](https://arxiv.org/abs/2510.19780) study parallel work and depth for general directed shortest paths. These computational measures differ.

A literature search through 14 December 2026 did not locate the same finite tradeoff on this family. This AI-assisted note is offered for review without a priority claim or external peer review.
