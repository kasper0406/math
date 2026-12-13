# Mathematics

AI-assisted research notes with proofs, source files and reproducible checks. Each note records which statements Lean checks. The notes have not undergone external peer review. Corrections and pointers to earlier work are welcome through issues.

## Lean certificates

The [verification file](lean/Certificates.lean) checks axiom reports and displays theorem statements. [Build and replay instructions](lean/README.md) use the pinned toolchain.

* [A rank-dependent growth bound](lean/docs/011.md) proves $\Gamma\ge n^3+n^{17/5}/(64\,640\,000 R^{2/5})$ for exact real or complex matrix multiplication, $n\ge1$, $64R\le n^3$ and $R^3\le n^8$. At $R=n^{9/4+o(1)}$ the guaranteed additive excess has exponent $5/2-o(1)$. [The algorithm statements](lean/GrowthAlgorithm.lean) start from correctness on all inputs.
* [Rectangular compression](lean/docs/006.md#rectangular-matrices-and-one-bond-compression) gives the exact Smith minimum at a single bond and proves stability under isometric field extensions. [Mixed changes within ties](lean/docs/002.md#a-class-with-arbitrary-mixing-inside-product-ties) treats a class of residue tensors with matched legs.
* [Quantitative growth and coefficient error](lean/docs/010.md) proves $\Gamma\ge n^3+n^3/(256\sqrt R)$ for exact real or complex matrix multiplication with $n\ge1$ and $2R\le n^3$. It also gives explicit tradeoffs for approximate formulas. [Fixed-budget growth](lean/docs/009.md) includes the qualitative argument for every $R<n^3$.
* [Smith costs on a fixed network](lean/docs/006.md#all-coordinates-of-a-fixed-network) proves a local criterion for global optimality over fields with divisible log value groups. [Contraction and finite stages](lean/docs/006.md#contraction-and-finite-stages) gives boundedness and approximation over finite extensions. [Grouped products](lean/docs/006.md#tensor-products-of-fixed-networks) gives subadditivity and a local test for equality when both input minima are attained. The full tree price remains partially formalized.

## Catalogue

| Date | Manuscript | Artifacts |
|---|---|---|
| 2026-12-12 | [Product count and coefficient growth in matrix multiplication](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/paper.pdf) | [Source](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/build/paper.tex) · [Lean scope](lean/docs/001.md) · [Checks](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/checks/check.py) |
| 2026-12-12 | [Filtered tensor products and finite-place prices](preprints/Filtered-tensor-products-and-finite-place-prices-December-12-2026/paper.pdf) | [Source](preprints/Filtered-tensor-products-and-finite-place-prices-December-12-2026/build/paper.tex) · [Lean scope](lean/docs/002.md) · [Transitions](preprints/Filtered-tensor-products-and-finite-place-prices-December-12-2026/transitions.md) · [Checks](preprints/Filtered-tensor-products-and-finite-place-prices-December-12-2026/checks/) |
| 2026-12-12 | [A four-site obstruction from binary shared labels](preprints/Four-sites-and-marginal-entropies-December-12-2026/) | [Checks](preprints/Four-sites-and-marginal-entropies-December-12-2026/checks/) |
| 2026-12-12 | [Arithmetic capacity and mixed precision in bilinear formulas](preprints/Mixed-precision-and-integral-orbits-December-12-2026/) | [Integral orbits](preprints/Mixed-precision-and-integral-orbits-December-12-2026/integer-followup.md) · [Checks](preprints/Mixed-precision-and-integral-orbits-December-12-2026/checks/) |
| 2026-12-12 | [Uniform increase and filtered operators](preprints/Uniform-increase-and-filtered-operators-December-12-2026/) | [Exact effects](preprints/Uniform-increase-and-filtered-operators-December-12-2026/effects.md) · [Lean scope](lean/docs/003.md) · [Checks](preprints/Uniform-increase-and-filtered-operators-December-12-2026/checks/) |
| 2026-12-13 | [Tree prices and coherent routing](preprints/Tree-prices-and-coherent-routing-December-12-2026/paper.pdf) | [Source](preprints/Tree-prices-and-coherent-routing-December-12-2026/build/paper.tex) · [Error exponents](preprints/Tree-prices-and-coherent-routing-December-12-2026/smoothing.md) · [Coherent preparation](preprints/Tree-prices-and-coherent-routing-December-12-2026/preparation.md) · [Algorithm](preprints/Tree-prices-and-coherent-routing-December-12-2026/algorithm.md) · [Lean scope](lean/docs/004.md) · [Checks](preprints/Tree-prices-and-coherent-routing-December-12-2026/checks/) |
| 2026-12-13 | [When does a delta memory beat a cache?](preprints/Delta-memory-and-deadlines-December-13-2026/paper.pdf) | [Source](preprints/Delta-memory-and-deadlines-December-13-2026/build/paper.tex) · [Lean scope](lean/docs/005.md) · [Checks](preprints/Delta-memory-and-deadlines-December-13-2026/checks/) · [Retrieval](preprints/Delta-memory-and-deadlines-December-13-2026/retrieval/CLOCK.md) · [Language modeling](preprints/Delta-memory-and-deadlines-December-13-2026/lm/) · [Prior work](preprints/Delta-memory-and-deadlines-December-13-2026/NOVELTY.md) |
| 2026-12-13 | [Smith costs on trees and adelic comparison](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/paper.pdf) | [Source](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/build/paper.tex) · [Lean scope](lean/docs/006.md) · [Checks](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/checks/) · [Prior work](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/PRIOR.md) |
| 2026-12-13 | [A four-party restriction rate determined by the Euclidean square](preprints/A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/paper.pdf) | [Source](preprints/A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/build/paper.tex) · [Lean scope](lean/docs/007.md) · [Checks](preprints/A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/checks/) · [Prior work](preprints/A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/PRIOR.md) |
| 2026-12-13 | [Square prices and hypergraph elimination](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/paper.pdf) | [Source](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/build/paper.tex) · [Lean scope](lean/docs/008.md) · [Checks](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/checks/) · [Prior work](preprints/Square-prices-and-hypergraph-elimination-December-13-2026/PRIOR.md) |
| 2026-12-13 | [A rank-dependent growth bound for matrix multiplication](preprints/A-rank-dependent-growth-bound-for-matrix-multiplication-December-13-2026/paper.pdf) | [Source](preprints/A-rank-dependent-growth-bound-for-matrix-multiplication-December-13-2026/build/paper.tex) · [Lean scope](lean/docs/011.md) · [Checks](preprints/A-rank-dependent-growth-bound-for-matrix-multiplication-December-13-2026/checks/frame_check.py) · [Prior work](preprints/A-rank-dependent-growth-bound-for-matrix-multiplication-December-13-2026/#relation-to-earlier-work) |

### The finite-place problem

The filtered product preprint gives a proof of tensor additivity for a local entropy optimization over finite extensions. The [uniform increase note](preprints/Uniform-increase-and-filtered-operators-December-12-2026/) proves the bound for all operations on a fixed weighted set and gives an inequality for several outcomes. The probability lists also yield a parameter-dependent version of the Smith data. The [Smith costs note](preprints/Smith-costs-on-trees-and-adelic-comparison-December-13-2026/) treats the four-site path and arbitrary finite weighted trees, including the local and adelic comparison bounds. The four-site obstruction concerns a specific class of classical entropy extensions. The mixed-precision note treats shared encoders under an accuracy hypothesis. These are paper proofs offered for review.

### What the first note proves

Consider a fixed exact bilinear formula for multiplying square matrices of side $n$ using $R$ scalar products. Assume only the products are rounded, independently, by unbiased binary stochastic rounding with $p\ge2$ fraction bits and unbounded exponents. There are exactly representable inputs of condition number one on which relative root mean square error is at least

$$
\frac{2^{-p}}{32}\sqrt{\frac{n^3}{R}}.
$$

The proof uses signed permutations and two possible scale factors per input. It applies to the specified error model. It makes no prediction about actual hardware or deterministic rounding.

For Frobenius coefficient growth the note proves an additive gap for $R<n^3$ and a polynomial ratio under a condition on the singular values. **The unconditional polynomial ratio at the $9/4$ exponent remains open here.**

See the [paper directory](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/) for context and reproduction, [Lean](lean/) for the formal proofs, and [history](history.md) for revisions.
