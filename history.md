# Revision history

## 13 December 2026

Verified [two limits on separate changes of basis](lean/docs/012.md) in Lean, including equal positive cyclic traces with $20R$ terms and a separate construction with linearly independent summands. Added [signed spectral tests](lean/docs/013.md) and a certified counterexample to uniform decay for a diagonal tensor. The weighted condition for exact multiplication remains open.

Verified [arbitrary testing orders and cancellation of a maximal-support factor](lean/docs/002.md#arbitrary-testing-orders-and-maximal-tuples) for the residue problem. Verified [a reduction to uniform balance with passive labels](lean/docs/002.md#reduction-to-uniform-marginals) for positive marginals with the stated height bounds. The uniform product theorem is an explicit hypothesis.

Published [a rank-dependent growth bound](preprints/A-rank-dependent-growth-bound-for-matrix-multiplication-December-13-2026/) with [Lean proofs](lean/docs/011.md) from correctness on arbitrary real or complex inputs. At $R=n^{9/4+o(1)}$ the guaranteed additive exponent above $n^3$ increases from $15/8$ to $5/2$. A supercubic bound remains open.

Verified [rectangular Smith compression and extension invariance](lean/docs/006.md#rectangular-matrices-and-one-bond-compression) for a single bond. Verified [a reduction to tied blocks and two classes of mixed changes](lean/docs/002.md#mixed-changes-on-the-residue-tensor) for residue tensors.

Verified [a quantitative growth gap and two error tradeoffs](lean/docs/010.md) in Lean, including the polynomial implication at a product budget with fourth power at most $L n^9$. The exact gap improves the earlier linear coefficient from $8$ to $6$. Verified [additional covariance lemmas](lean/docs/009.md) separately.

Verified [contraction, finite-stage infima and tensor subadditivity](lean/docs/006.md#contraction-and-finite-stages) for fixed networks. The unrestricted reverse inequality is still open in Lean.

Added [complete Lean proofs](lean/docs/009.md) of strict and robust growth gaps at a fixed product budget. Added partial transpose identities and a conditional scalar estimate as separate intermediate lemmas. Added [guarded axiom reports](lean/Certificates.lean).

Verified [transport of network costs and descent of optimality certificates](lean/docs/006.md#isometric-extensions) along isometric field embeddings.

Proved [local and global equivalence](lean/docs/006.md#all-coordinates-of-a-fixed-network) in Lean for arbitrary changes of coordinates at every bond endpoint of a fixed loop-free network with divisible log value group.

Added a [Gaussian sign prediction example](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/gaussian-signs.md) on the limits of interpreting the square rank threshold as a compression rule. The example has a paper proof and small numerical checks.

Extended the [Smith formalization](lean/docs/006.md) through square diagonalization, uniqueness, power sums, the two-ended first variation and the local-to-global inequality for a common coordinate chart. A separate [mixed-basis theorem](lean/SmithMixed.lean) assumes separation of the charged support. The general tree product and adelic comparison remain paper proofs.

Updated the [Lean project](lean/) to Lean 4.34.1 and the Mathlib revision in OpenAI's math library. Added the [inverse rank bound and a concrete rank test](lean/docs/008.md) for the scalar square curve and a [checklist of Smith proof coverage](lean/docs/006.md).

Released [Square prices and hypergraph elimination](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/) with simultaneous projection, a sharp asymptotic rank budget for copied matrices and [partial Lean proofs](lean/docs/008.md). Added Lean proofs for [Smith gaps](lean/docs/006.md) and [square rate and selection estimates](lean/docs/007.md).

Released [A four-party restriction rate determined by the Euclidean square](preprints/A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/) with an exact rate, a comparison invisible to all tree prices, tradeoffs for retaining shared labels and [partial Lean proofs](lean/docs/007.md).

Released [Smith costs on trees and adelic comparison](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/) with a four-site example over the Gaussian rationals, a proof for finite weighted trees, obstructions to ground-field optimization and finite attainment, and [partial Lean proofs](lean/docs/006.md).

Released [When does a delta memory beat a cache?](preprints/Delta-memory-and-deadlines-December-13-2026/) with a sharp hard-write ratio, [partial Lean proofs](lean/docs/005.md), and separate experiments on binary retrieval and next-byte prediction.

Released [Tree prices and coherent routing](preprints/Tree-prices-and-coherent-routing-December-12-2026/), drafted 12 December, with two supplements on [exact preparation](preprints/Tree-prices-and-coherent-routing-December-12-2026/preparation.md) and [certified computation](preprints/Tree-prices-and-coherent-routing-December-12-2026/algorithm.md). [Lean](lean/docs/004.md) checks the routing entropy maximum and scalar iteration estimates.

Added the [exponential smoothing curve](preprints/Tree-prices-and-coherent-routing-December-12-2026/smoothing.md) for a central edge with attached leaves. This includes a rate theorem with prescribed infidelity in the coherent supply model and a [partial compression proof](lean/Compression.lean) in Lean.

## 12 December 2026

Initial research preprint on [product count and coefficient growth](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/paper.pdf). Includes real coefficient inequalities and scalar grid estimates in Lean. The projection and stochastic-rounding proofs are in the manuscript.

Added [filtered tensor products](preprints/Filtered-tensor-products-and-finite-place-prices-December-12-2026/), with transition and plateau supplements, a [four-site obstruction](preprints/Four-sites-and-marginal-entropies-December-12-2026/) and a [mixed-precision extension](preprints/Mixed-precision-and-integral-orbits-December-12-2026/). These notes have reproducible finite checks. No new Lean coverage is claimed.

Added [uniform increase and exact effects](preprints/Uniform-increase-and-filtered-operators-December-12-2026/) and partial Lean formalizations of the [filtered product](lean/docs/002.md) and [weighted matrix](lean/docs/003.md) arguments. The full theorems remain paper proofs.
