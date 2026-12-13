# Smith costs on trees and adelic comparison

[Paper](paper.pdf) · [LaTeX](build/paper.tex) · [Prior work](PRIOR.md) · [Checks](checks/README.md) · [Gaussian rational example](checks/supplement.md) · [Lean scope](../../lean/docs/006.md)

13 December 2026 · AI-assisted research note for review. No external peer review or priority claim.

**Can a mixed change of basis lower the price of a product on the four-site path?** The paper proves that the answer is no for the following infimum over finite extensions. The argument works on every finite tree with positive edge lengths.

## The path formula

For lengths $a,b,c>0$ and $\lambda>0$, restrict the two end spaces to their flattening images in orthonormal coordinates. Write $S_p(M)=(\sum_i s_i(M)^p)^{1/p}$, where $s_i$ are the absolute values of nonzero Smith entries. Put

$$
 Y=(L^{-1}\otimes I\otimes I\otimes J^{-1})X,\qquad
 P_v(X)=\lambda\log\inf_{L,J}S_{\lambda/a}(L)\,S_{\lambda/b}(Y_{AB\mid CD})\,S_{\lambda/c}(J).
$$

The invertible leaf maps range over arbitrary finite extensions. The middle matrix already accounts for all middle changes of basis. Use natural logs, $P_v(0)=-\infty$ and the extension of the usual absolute value with $|\ell|_v=1/\ell$ above a rational prime $\ell$.

**Why it works.** Give the two ends of each edge independent norms. The derivative of the logarithmic Smith cost is a weighted sum of derivatives of the largest log minors. At a strict gap, reduction of the corresponding normalized exterior power has rank one. The maximizing minors then consist of all combinations of a maximizing row set and a maximizing column set. This separates the two ends. Inside a tie the relevant weight difference is zero. Consequently checking optimality one vertex at a time suffices, and the earlier filtered product theorem applies separately at each vertex.

**One common law.** In bases that pair equal edge labels, sample an entire consistent internal labelling. The entropy term is $\sum_e a_e h(q_e)$ for its edge marginals. Add $\lambda$ times the expected log magnitude of the corresponding product of vertex and edge coefficients, using the maximum norm on each physical vector. Maximize over laws and minimize by infimum over matched bases. Section 4 proves equality to the price and gives the corresponding minimum for the geometric value $H$ with the magnitude term omitted.

## Checklist

| Status | Statement and boundary |
|---|---|
| Proved in the paper | Root independence and grouped tensor additivity on fixed finite trees, including mixed bases and ties formed only on products. |
| Proved in the paper | For block labels spanning the tree, direct sums have scale $W=\sum_e a_e>0$ at finite places. The earlier complex result has scale $W+\lambda/2$. The geometric scale is $W$. |
| Proved in the paper | Scalar covariance, contraction monotonicity, continuity, subdivision, a movement bound, translation invariance on a line and exact finite-place increase with all local spectators. |
| Proved in the paper | For nonzero tensors over totally imaginary number fields, $P_v\le H+\lambda\log\Vert X\Vert_v$, $\sum_v n_v(P_v-H)\ge0$, equality $P_v=H$ outside finitely many places and the limit $P_v\to H$ at zero parameter. |
| Refuted | The largest Smith number always has a derivative splitting between the two ends. The two-dimensional identity with opposite row and column expansions fails. |
| Refuted | Ground-field bond matrices always suffice, or a finite extension always attains the infimum. Section 6 gives rank-two wire examples for both failures. |
| Open here | A corresponding explicit formula for crossing cuts such as the Euclidean square, and uniqueness or identification with a plane construction. |

The paper uses the [filtered product theorem](../Filtered-tensor-products-and-finite-place-prices-December-12-2026/) and the [complex tree theorem](../Tree-prices-and-coherent-routing-December-12-2026/) in this repository. For branching trees the lower comparison uses [Chen and Yuan, Theorem 1.2](https://arxiv.org/abs/2611.28474). For a path, root at an endpoint and project onto a physical coordinate at each vertex. The resulting comparison uses ordinary slopes of individual grades.

## Reproduction and limits

Run the [five Python scripts](checks/README.md) with assertions enabled. They check exact finite instances, including 1,728 changes of basis, a weighted Hall test covering 5,234,728 adapted basis pairs over the two-element field, 600 derivative cases, a product-formula example and two negative controls. These computations cannot exclude every improvement over all extensions. The [Lean development](../../lean/docs/006.md) checks square Smith diagonalization, the two-ended first variation, local and global optimality over arbitrary invertible changes on a fixed loop-free network with divisible log value group and a restricted mixed-basis theorem. General tree additivity and adelic comparison remain paper proofs.

To rebuild the PDF, run the following in this directory.

~~~sh
cd build
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cp paper.pdf ../paper.pdf
~~~
