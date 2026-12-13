# A rank-dependent growth bound for matrix multiplication

[Proof note](paper.pdf) · [LaTeX](build/paper.tex) · [Lean theorem](../../lean/GrowthAlgorithm.lean) · [Verification guide](../../lean/docs/011.md) · [Examples](checks/frame_check.py)

13 December 2026 · AI-assisted research note. No external peer review or priority claim.

How close to the minimum coefficient growth $n^3$ can an exact formula stay when its product count drops far below $n^3$?

For each product in a bilinear algorithm let $g_t$ be the product of the Frobenius norms of the two input forms and the output matrix. Put $\Gamma=\sum_tg_t$. If the algorithm multiplies $n\times n$ matrices over the reals or complexes using at most $R$ products, $n\ge1$, $64R\le n^3$ and $R^3\le n^8$, Lean checks the polynomial form of

$$
\Gamma\ \ge\ n^3+\frac{n^{17/5}}{64\,640\,000\,R^{2/5}}.
$$

At $R=n^{9/4+o(1)}$ the guaranteed **additive** excess has exponent $5/2-o(1)$. The bound permits $\Gamma/n^3$ to tend to one. Whether this ratio must grow polynomially remains open here.

The proof uses the coefficients that must vanish as well as the ones that must equal one. When growth is small, many terms must be close to compatible rank-one factors. The exact coefficient equations bound how much their aligned approximations can concentrate. After removing a controlled set of directions, the remaining mass needs enough products to carry it. A squared partial transpose controls the loss in this argument.

## Subsequent Lean results

* [Separate changes of basis](../../lean/docs/012.md) gives two exact constructions and a limitation of individual invariant bounds. Run the [rational examples](checks/gauge_check.py) with Python 3.10+ and assertions enabled.
* [Signed spectral tests](../../lean/docs/013.md) give a sufficient condition for a multiplicative penalty and show a limitation of a coordinatewise test on a diagonal tensor. The sufficient condition for exact multiplication remains open.

## Reproduction

From this directory, with Python 3.10+ and a TeX installation, the following commands run the examples and rebuild the note.

~~~sh
python3 -B checks/frame_check.py
python3 -B checks/gauge_check.py
(cd build && pdflatex -halt-on-error paper.tex && pdflatex -halt-on-error paper.tex)
~~~

The frame example checks the full tensor and three contractions after complex basis changes in a seven-product formula. A deliberately conjugated input must fail. A second check tests the partial transpose identities and 729 pairs of vectors. These are small regression tests with Gaussian integer inputs in Python complex arithmetic. The seven-product example falls outside the theorem's size range. The gauge example uses exact fractions for the two 20R constructions through side three, before any thinning. The general growth proof is in [Lean](../../lean/docs/011.md).

## Relation to earlier work

* [Derksen](https://arxiv.org/abs/1308.3860) treats the nuclear norm of matrix multiplication. [Dai and Lim, Theorem 3.3](https://arxiv.org/pdf/2207.08769) relate coefficient growth to a forward-error upper bound. [Demmel et al.](https://arxiv.org/pdf/math/0603207#page=5) allow polynomial factors in normwise stability. A lower bound on a coefficient measure alone gives no lower bound on realized roundoff.
* [Turner](https://doi.org/10.7298/gbet-ps76), [Dumas, Pernet and Sedoglavic, §4.4](https://arxiv.org/pdf/2506.19405#page=29) and [Xie et al., §3.2 and Appendix C](https://arxiv.org/pdf/2609.26077#page=6) address fixed-size questions. In particular Xie et al. give the real seven-product $2\times2$ minima $2\sqrt2+16/\sqrt3$ for $\Gamma$ and $200/9$ for $\sum_tg_t^2$. The question here concerns a budget varying with dimension.
* [Haagerup and Musat, equations (4.10)–(4.11)](https://arxiv.org/pdf/1408.6476#page=11) give a route to the one-sided partial transpose estimate. [Nha and Zubairy, equation (6)](https://arxiv.org/pdf/0805.0619#page=2) give a related variance test. Here the squared witness is transposed back to test an excess covariance against the exact coefficient equations.
* The [arithmetic exponent theorem](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex) motivates the choice of budget. Our finite inequalities take the product count as an input. They are independent of any claim about the optimal arithmetic exponent.

The search covered tensor nuclear rank, stability of fast multiplication, fixed-size coefficient optimization, and partial transpose inequalities. We have not located the same growing-dimension bound in those sources. The search cannot establish priority.
