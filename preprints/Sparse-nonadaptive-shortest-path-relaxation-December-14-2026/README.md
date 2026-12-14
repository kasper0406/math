# A quadratic lower bound for nonadaptive relaxation on sparse digraphs

14 December 2026 · [Four-page note](paper.pdf) · [LaTeX source](build/paper.tex) · [Main Lean theorem](lean/SparseWorstResult.lean) · [Replay](checks/verify.py)

**An arc order fixed before the weights are known can require a quadratic number of relaxations even on a sparse directed graph.** This matches the order of the usual Bellman–Ford upper bound on this family. The construction uses just two positive integer weights. Its constants are large. The result is asymptotic and specific to schedules of single-arc relaxations.

### Precise statement

Take $n$ core vertices and a new source, with one arc from the source to every core vertex. Give the algorithm all direct source labels at no cost. Each subsequent step updates one label by the minimum of its current value and one incoming offer. The schedule can depend on the unweighted graph, the source and random coins. The output must be the distance labels. Stopping can depend on observed values.

There exist absolute positive integers $C,N$ such that for every $n\ge N$ there is a simple loopless graph with $131073n$ arcs and a family of inputs with the following property. For **every** finite nonempty multiset of schedules there is a single input on which at most one quarter of those schedules ever obtain the correct target distance within $\lfloor n^2/C\rfloor$ steps. The test target can depend on the input. Correct single-source output has to include it.

The theorem [SparseWords.sparse_lower_bound](lean/SparseWorstResult.lean) includes the graph construction, the exact shortest-path witness and lower inequality, the actual relaxation recursion, and the averaging statement. In [SparseWorstRelax](lean/SparseWorstRelax.lean), `seed` encodes the extra source, `cost` defines the internal weights, `Trip` defines source walks, `run` performs each min-plus update and `Success` allows any stopping time up to the budget. The theorem permits arbitrary ordered pairs in the schedule. Nonedges cost the high price and cannot help with the test target.

[The stronger finite counting bound](lean/SparseWorstRelax.lean) gives one distribution on which each fixed schedule succeeds on at most a $2n/4^\ell$ fraction by step $4\ell^2$, with $\ell=\lfloor n/K\rfloor$ for an absolute $K$. Averaging over that finite distribution works for any input-independent random draw of schedules. Thus constant per-input success requires quadratic worst-input expected work. These last probabilistic corollaries are stated on paper.

**Scope.** This leaves unrestricted exact single-source shortest paths open. The example itself is easy for adaptive methods. With two distinct weights, two FIFO queues suffice to process the offers in distance order in linear time.

### Proof map

| File | Role |
|---|---|
| [SparseGraph](lean/SparseGraph.lean) | Builds a bounded-degree digraph with few internal arcs on all small vertex sets using conditional expectations. |
| [SparseWalks](lean/SparseWalks.lean) | Proves the depth-first stack lemma and counts distinct paths from independent choices of groups of four outgoing arcs. |
| [SparseCounting](lean/SparseCounting.lean) | Colors the arcs of each schedule block and counts paths in both directions. |
| [SparseWorst](lean/SparseWorst.lean) | Constructs the graph and path family before quantifying over the block sequence. |
| [SparseWorstRelax](lean/SparseWorstRelax.lean) | Forces any successful run to visit the cheap path arcs in order and proves the finite coverage bound. |
| [SparseWorstResult](lean/SparseWorstResult.lean) | Proves a quadratic deadline and one hard test for each multiset of schedules. |

### Replay

Use the repository's [pinned Lean project](../../lean/README.md) with its Mathlib dependencies prepared. From the repository root run

~~~sh
python3 preprints/Sparse-nonadaptive-shortest-path-relaxation-December-14-2026/checks/verify.py
python3 preprints/Sparse-nonadaptive-shortest-path-relaxation-December-14-2026/checks/sparse_check.py
~~~

The standalone replay uses Lean 4.34.1. It compiles into a fresh temporary directory, checks 26 axiom reports against propositional extensionality, classical choice and quotient soundness, and replays all six modules with Lean's checker. It does not import any unrelated research modules. The second command checks the update logic on 46,656 small schedules, 500 longer examples and 500 block price calculations. These examples do not instantiate the asymptotic construction.

### Relation to earlier work

[Eppstein, Theorem 3 and Section 5](https://arxiv.org/pdf/2305.09230#page=13) obtains $\Omega(mn/\log n)$ and asks whether the sparse gap can be closed. [Hu and Kozma, concluding discussion](https://arxiv.org/pdf/2402.10343#page=13) give sharp deterministic constants for complete graphs and describe the sparse gap separately. [Atalig and collaborators](https://doi.org/10.4230/LIPIcs.ISAAC.2024.8) study a different model of adaptive operations. The proof here addresses the sparse fixed-schedule question by a local sparsity and two-direction counting argument. A literature search through 14 December 2026 did not locate the same sparse bound. This is an AI-assisted result presented for review, with no assertion of priority or external peer review.
