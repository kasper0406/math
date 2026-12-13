# Square prices and hypergraph elimination

[Paper](paper.pdf) · [LaTeX](build/paper.tex) · [Prior work](PRIOR.md) · [Lean coverage](../../lean/docs/008.md) · [Checks](checks/check.py) · [Output](checks/results.txt)

13 December 2026 · AI-assisted research note for review. No external peer review or priority claim.

**Do the wire lengths of a square determine the price of every tensor?** This remains open here. We prove that all compatible spectral points agree on a class of network capacities, and we give convergent bounds for the possible prices of any individual tensor over an effectively presented countable field.

## A network with hidden parties

Fix the four visible parties at the corners of a square of side $1/2$. This sets the price of a four-party binary label to $\log 2$. Double all log prices for unit side length.

A hyperedge $e$ carries an independent shared index of dimension $q_e$ at all its parties. A hidden party can contract all its local indices against a linear functional, jointly across many copies. The best attainable log price per copy on the visible parties is

$$
 \min_{\text{hidden positions in the square}} \sum_e (\log q_e)\,
 \frac{\operatorname{perimeter}(\operatorname{conv}\{p_i:i\in e\})}{2}.
$$

Use the length for a segment. One common placement must serve every edge. Theorem 1 proves this convex formula for every field. The geometric step is Lemma 3, which controls every subset's shared-label cost simultaneously. For ordinary two-party wires the metric formula was already proved by [Zhou](https://arxiv.org/pdf/2611.38525v3#page=57).

## What the rank constraint buys

Copy the row and column of a matrix $M$ to opposite sides of the square, giving the tensor $\sum M_{ij} e_i\otimes e_i\otimes e_j\otimes e_j$. For $N$ rows and columns, allow rank at most $N^\rho$. Theorem 4 gives the following asymptotic maximum log price divided by $\log N$.

| Rank exponent | Capacity |
|---|---|
| $0$ | $1$ |
| $3/5$ | $6/5$ |
| $0\le \rho\le 1/\sqrt 2$ | $(1+\rho+\sqrt{1-\rho^2})/2$ |
| $\rho\ge 1/\sqrt 2$ | $(1+\sqrt2)/2$ |

The finite-size upper bound holds for every matrix. The matching lower bound is an asymptotic statement about the best matrices in the family. A single sequence witnesses the limit uniformly over the square spectral points. The basis enumeration giving that sequence can be very large.

An [exact Gaussian sign prediction example](gaussian-signs.md) shows why the plateau does not imply a universal rank rule for neural network compression.

## Checklist

* **Proved in the manuscript** — simultaneous projection, hypergraph elimination, the rank curve and uniform witnesses.
* **Proved for individual prices** — the minimum price of any tensor over the square family occurs on a homogeneous spectral plane. If shrinking a patch strictly decreases a test, there are continuously many square points. The character-table price is fixed by the planar reduction and [OpenAI's Fourier theorem](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/geometry.tex).
* **Reconstruction** — Section 5 gives a nested finite semialgebraic hierarchy over countable effective fields such as $\mathbb Q(i)$. An independent compact optimization criterion uses the preceding [conversion pair](../A-four-party-restriction-rate-determined-by-the-Euclidean-square-December-13-2026/). Neither procedure is claimed efficient.
* **Open** — uniqueness on all individual tensors, an example of strict decrease, a general single-copy formula, and the positive-parameter arithmetic square.
* **Formal verification** — Lean checks the scalar projection estimates under explicit geometric hypotheses, the exact scalar rank minimization, and the compact selection and uniqueness criterion. The projection construction and spectral extension argument are paper proofs. See the [detailed boundaries](../../lean/docs/008.md).

## Reproduce

Run these commands here with Python 3.11 or later and pdfLaTeX.

~~~sh
python3 -B checks/check.py
cd build
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cp paper.pdf ../paper.pdf
~~~

The script checks by exhaustive binary-field arithmetic that the two auxiliary contractions give exactly the rank-constrained families in four small formats. Four scalar special cases use rational arithmetic. The 3,500 cost comparisons and 24 planar anchor estimates in Euclidean three-space are floating-point diagnostics. No numerical experiment certifies the general geometric argument.
