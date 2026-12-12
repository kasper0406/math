# Mathematics

AI-assisted research notes with proofs, source files and reproducible checks. Each note records which statements Lean checks. The notes have not undergone external peer review. Corrections and pointers to earlier work are welcome through issues.

## Catalogue

| Date | Manuscript | Artifacts |
|---|---|---|
| 2026-12-12 | [Product count and coefficient growth in matrix multiplication](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/paper.pdf) | [Source](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/build/paper.tex) · [Lean scope](lean/docs/001.md) · [Checks](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/checks/check.py) |

### What the first note proves

Consider a fixed exact bilinear formula for multiplying square matrices of side $n$ using $R$ scalar products. Assume only the products are rounded, independently, by unbiased binary stochastic rounding with $p\ge2$ fraction bits and unbounded exponents. There are exactly representable inputs of condition number one on which relative root mean square error is at least

$$
\frac{2^{-p}}{32}\sqrt{\frac{n^3}{R}}.
$$

The proof uses signed permutations and two possible scale factors per input. It applies to the specified error model. It makes no prediction about actual hardware or deterministic rounding.

For Frobenius coefficient growth the note proves an additive gap for $R<n^3$ and a polynomial ratio under a condition on the singular values. **The unconditional polynomial ratio at the $9/4$ exponent remains open here.**

See the [paper directory](preprints/Rank-and-growth-in-matrix-multiplication-December-12-2026/) for context and reproduction, [Lean](lean/) for the formal proofs, and [history](history.md) for revisions.
