# Filtered tensor products and finite-place prices

[Manuscript](paper.pdf) · [LaTeX source](build/paper.tex) · [Transition theory](transitions.md) · [Plateau criterion](plateau.md)

AI-assisted preprint, 12 December 2026. Paper proof for review. No external peer review. [Partial Lean verification](../../lean/docs/002.md) covers the entropy calculation, the upper inequality for families of charts and the leading ballot lemma. The full product theorem remains unformalized.

The proposed theorem concerns a fixed list of weighted legs, with isometric basis changes over arbitrary finite extensions. The essential algebraic step is Theorem 2. A tensor is balanced if **every** basis adapted to the flag of increasing probabilities supports a law with the indicated marginals. The proof argues that this property survives products, including mixing inside ties that appear only in the grouped tensor. It uses the Steinberg-module argument in [Barez, Lemma 2.1](https://hexagonmath.org/pdf/2612.01299v1). Section 7 relates this condition to local minimization.

For each active leg form the multiset with entries $e^{P/W}p_j$ from its optimal probabilities and $W=\sum_i a_i$. Fully labelled sums concatenate these lists when at least two legs are active. Grouped products multiply the entries pairwise. The two-leg case gives the powered absolute Smith entries. In higher order the lists can change regime at finite parameter values.

The [transition supplement](transitions.md) explains the finite rational polyhedron controlling all positive parameters. The [four-site note](../Four-sites-and-marginal-entropies-December-12-2026/) limits an attempted extension to other geometries. The [uniform increase note](../Uniform-increase-and-filtered-operators-December-12-2026/) handles arbitrary spectator factors with fixed singleton weights. Full Euclidean compatibility remains open here.

## Reproduction

Run the following from this directory. The first script uses UV to resolve pinned dependencies. Linear programming identifies candidate columns, then rational arithmetic verifies the laws. The second script uses the Python standard library. The finite examples do not test all fields or bases.

```sh
uv run checks/finite_product_checks.py
python3 checks/transition_checks.py
cd build
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
