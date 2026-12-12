# Product count and coefficient growth in matrix multiplication

[PDF](paper.pdf) · [LaTeX](build/paper.tex) · [Verification scope](../../lean/docs/001.md) · [Exact tests](checks/check.py)

The main results are the additive gap in Theorem 2 and the three-scale stochastic-rounding bound in Theorem 5. Proposition 3 gives one sufficient condition for a polynomial growth penalty. Section 3 gives a counterexample to proving a strict gap using only the required coefficients.

The quadratic coefficient functional is used in [Xie et al.](https://arxiv.org/abs/2609.26077). The Euclidean factor is studied in [Dai and Lim](https://arxiv.org/abs/2207.08769). These are prior work. The finite-scale argument and all-size projection estimate are presented for review without a claim of priority.

## Reproduction

Run these commands from this directory. The checks require Python 3.10+ and use no external libraries. Keep assertions enabled.

```sh
python3 checks/check.py
cd build
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The script verifies the two side-two formulas, the rearranged identity, coefficient totals, conditional variances on all signed permutation pairs at five precisions, and a sample of 1,290 mantissa and precision combinations. It also checks a spurious coefficient in the block relaxation. These are finite checks. The proofs of the universal statements are in the paper.
