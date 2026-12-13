# A four-party restriction rate determined by the Euclidean square

[Paper](paper.pdf) · [LaTeX](build/paper.tex) · [Literature review](PRIOR.md) · [Checks](checks/check.py) · [Output](checks/results.txt) · [Lean scope](../../lean/docs/007.md)

13 December 2026 · AI-assisted proof for review. No external peer review or priority claim.

**What does a square detect that every tree misses?** Put parties $A,B,C,D$ in cyclic order. Each wire $E_{ij}(q)$ carries an independent shared index of dimension $q$. The symbol $\oplus$ includes a separate block label at all four parties.

* The source $X$ offers two alternatives. In one block $AB$ and $CD$ each share a three-valued index. In the other $BC$ and $DA$ do.
* The target $Y$ has three blocks. In either of the first two, $AC$ and $BD$ each share a binary index. The third is a scalar.

The question is how many target copies local linear maps can extract from many independent source copies. No communication or approximation is built into a restriction.

| Test | Source | Target |
|---|---:|---:|
| Each one-party rank | 6 | 5 |
| Each side-split rank | 10 | 9 |
| Diagonal-split rank | 18 | 3 |
| Every normalized tree price | strictly higher | strictly lower |
| Square value after exponentiating the price divided by 2 | 6 | $1+2^{1+\sqrt2}\approx 6.33029$ |

The tree comparisons all permit a one-for-one conversion. The square excludes it. The exact limiting number of targets per source, over any field, is

$$
 \frac{\log 6}{\log(1+2^{1+\sqrt2})}\approx 0.97096137.
$$

**Why this is sharp.** Normalize a shared four-party bit to log value $\log 2$. The copying inequality bounds the side perimeter from below. The squared quadrilateral inequality and Ptolemy's inequality bound the sum of the diagonals from above. Together they show the square is extremal among all spectral points. Strict spectral comparison gives achievability below the limit. The construction of the necessary local maps is nonconstructive.

## Implications for arithmetic prices

On a fixed tree the [Smith formula](../Smith-costs-on-trees-and-adelic-comparison-December-13-2026/) permits optimizing a single realization. Product equality ensures that joint basis changes on many copies cannot improve its cost per copy. At a finite place an operation's largest possible price increase with any spectators even equals the price of its coefficient tensor.

On the unit square the same two tensors give a strict reversal at every finite place for every positive parameter. All coefficients are units, so the scalar term disappears. Any coordinatewise nondecreasing function of the input's tree prices would preserve their ordering. This rules out such a function even given the whole family of weighted trees. A construction using other information about the input remains possible.

## Checklist

* **Proved in the paper.** Exact rate, characterization of all optimizing wire distances, and the obstruction for monotone combinations of tree values.
* **Proved in the paper.** Two limits of asymptotic overheads recover the extreme log values of any further tensor across the spectral points with square wire distances. For a unit square, double these normalized logs to get prices.
* **Proved in the paper.** The full tradeoff between producing two equal diagonal wires and retaining a common label for binary source wires. For source dimension $q\ge3$, the tradeoff is proved through diagonal log rate $(\log q)/\sqrt2$.
* **Already forced by previous axioms.** Prices of expressions made from scalars, products and labelled sums. Section 6 gives a direct arithmetic comparison on this class.
* **Open here.** A deterministic Smith-type evaluation on general square tensors, uniqueness of the spectral point given the wire metric, the higher-rate tradeoff for $q\ge3$ and efficient finite-size conversion maps.

## Reproduction

Run in this directory with Python 3.11 or later and pdfLaTeX.

~~~sh
python3 -B checks/check.py
cd build
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cp paper.pdf ../paper.pdf
~~~

The binary-field ranks, polynomial identity and elementary integer inequalities are exact. The rate decimal, sample tradeoffs and 5,151 relaxed geometric tests use floating point. The grid includes points that need not be spectral metrics. Neither the grid nor the partial [Lean proofs](../../lean/Square.lean) certify the tensor restriction theorem.
