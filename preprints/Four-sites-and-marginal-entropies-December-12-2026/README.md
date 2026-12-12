# A four-site obstruction from binary shared labels

AI-assisted research note, 12 December 2026. Paper proof for review. No Lean verification.

**Result.** No concave linear combination of classical marginal entropies of one law, even with arbitrary signed coefficients and a minimization over product bases, gives the required global shared-label prices on four distinct Euclidean sites. The same obstruction applies at every finite place for every $\lambda>0$. It already occurs in format $2\times2\times2\times2$ with unit coefficients and product spectators.

The optimal worst error on the eleven binary labels in this class is exactly $(2\sqrt2-2)\log(2)/9$ on a unit square and $(6-9\arccos(-1/3)/\pi)\log(2)/17$ on a regular unit tetrahedron. This optimizes only the eleven label tests. No other spectral law is imposed on the approximators.

## Proposal and scope

Let $V=\{1,2,3,4\}$ and $h$ denote Shannon entropy in nats. The proposed replacement for the [three-site entropy term](../Filtered-tensor-products-and-finite-place-prices-December-12-2026/paper.pdf) is
$$
 A(q)=\sum_{\varnothing\ne S\subseteq V} c_S h(q_S),
$$
where $q_S$ is the marginal on the indicated tuple. Require concavity on the full binary probability simplex. The coefficients can depend on the geometry, place and parameter, but must be shared between tensors in this fixed format. Globally take the infimum over complex product bases of the maximum of $A$ over laws on nonzero entries. At finite places add $\lambda\sum_e q_e\log|t_e|_v$ inside the maximum and use integral isometries over all finite extensions. The coefficient term is affine in $q$, so it cannot change the concavity test.

For $I\subseteq V$ of size at least two, let $D_I$ be a binary shared label on $I$ tensored with a fixed basis vector at each other site, keeping all spaces two-dimensional. It should cost $W(I)\log 2$ globally and at finite places. This follows from taking a fully labelled sum of two units on $I$ and inserting product spectators. Here $W(I)=\sqrt{2\pi}\,\mathbb E\max_{i\in I}\langle x_i,g\rangle$ for a standard Gaussian $g$. Use the [adelic paper's normalization](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L339-L419). The square belongs to its plane. The tetrahedron tests the extension of this normalization to $\mathbb R^3$.

## Two lemmas

**1. Concavity criterion.** Call a family of nonempty subsets upward closed if it contains every superset of every member. Concavity is equivalent to
$$
 \sum_{S\in\mathcal U}c_S\ge0 \qquad\text{for every upward closed }\mathcal U. \tag{1}
$$
For necessity let $q_0$ be uniform on the binary words whose sets of ones lie outside $\mathcal U$, including the empty set. Mix in mass $t$ at $1111$. In marginal $S$ the new all-ones symbol was absent precisely if $S\in\mathcal U$. Therefore the concavity gap between the mixture and the chord equals
$$
 t\log(1/t)\sum_{S\in\mathcal U}c_S+O(t).
$$
A negative sum contradicts concavity as $t\downarrow0$. This proof works for arbitrary numbers of variables with at least two symbols each.

Conversely, for any mixture with component label $J$, the Jensen gap of $h(q_S)$ is the mutual information $I(J;X_S)$. It is nonnegative and increases under inclusion of $S$. Any such set function is a nonnegative linear combination of indicators of its upward closed superlevel sets, by summing successive differences. This proves sufficiency and the useful implication
$$
 f\ge0,\quad f(S)\le f(S')\ (S\subseteq S')
 \quad\Longrightarrow\quad \sum_S c_S f(S)\ge0. \tag{2}
$$
Compare the sufficient concavity condition of [Loh and Wibisono, Theorem 1](https://arxiv.org/pdf/1410.7098) for reweighted Kikuchi entropy.

**2. The basis minimization cannot change a binary label.** For the global and finite proposals,
$$
 \frac{\mathrm{value}(D_I)}{\log 2}=b_I:=\sum_{S\cap I\ne\varnothing}c_S. \tag{3}
$$
Indeed $b_I\ge0$ by (1). The displayed basis gives $b_I\log2$ by maximizing binary entropy. To prove the reverse inequality we need a law on the transformed label support with uniform one-site marginals on $I$. At finite places we work on the reduction of the transformed tensor, so the resulting law costs zero in the coefficient term. Every reduced leg matrix is invertible. A spectator can be fixed to any nonzero coordinate, or any unit coordinate locally.

Here is an elementary verification of that support fact over any field. For $k=|I|$ even, write $t$ for the transformed label (omitting spectators) and form
$$
 Q(t)=\sum_{e:\,e_1=0}(-1)^{|e|}t_e t_{\bar e}.
$$
It equals the product of the $k$ determinants. In characteristic zero twice this polynomial contracts two copies by the standard alternating form on each leg. Each matrix scales the alternating form by its determinant, and $Q(D_I)=1$. The resulting identity has integer coefficients and hence also holds in characteristic two. Thus a complementary pair survives. For $k=3$ take the discriminant of the determinant pencil of the two matrix slices. It equals the square of the product of the three determinants by the transformation rule for binary quadratics, or direct expansion. Every monomial uses both symbols twice on every leg. A nonzero monomial supplies the law by counting its four entries with multiplicity. See also the [binary proof](../Filtered-tensor-products-and-finite-place-prices-December-12-2026/paper.pdf).

For this law, $f(S)=h(q_S)-\mathbf1_{S\cap I\ne\varnothing}\log2$ is nonnegative and increasing. On spectator-only sets it is zero, and extending an active set increases entropy. Apply (2) to get $A(q)\ge b_I\log2$. This proves (3), including for bases after arbitrary field extensions.

## The contradiction

Write $b=b_V$ and $t_i=b_{V\setminus\{i\}}$. Equation (3) forces
$$
 c_i=b-t_i,\qquad c_{ij}=b-b_{V\setminus\{i,j\}}-c_i-c_j.
$$
Consequently the upward family of sets of size at least three has coefficient sum
$$
 \sum_{|S|\ge3} c_S=3b+\sum_{i<j}b_{ij}-2\sum_i t_i. \tag{4}
$$
Every triangle has $W$ equal to its semiperimeter. At the requested label values the right side is $3W(V)-\sum_{i<j}d_{ij}=-G$. In fact $G>0$ for **any four distinct Euclidean sites**. For a Gaussian projection ordered as $y_1<y_2<y_3<y_4$, the sum of all six distances on the line is $3(y_4-y_1)+(y_3-y_2)$. Multiply expectations by $\sqrt{2\pi}/2$ to obtain
$$
 G=\sum_{i<j}d_{ij}-3W(V)=\frac{\sqrt{2\pi}}{2}\mathbb E(y_3-y_2)>0.
$$
Almost sure distinctness follows from the sites being distinct. This contradicts (1). In particular mixing the uniform law on words of weight at most two with a tiny mass at $1111$ tests the obstruction directly. The middle gap measures precisely the hyperplane cuts that put two sites on either side.

**Quantitative consequence.** If the worst error on the eleven numbers $b_I$ is $e$, then (4) gives $17e\ge G$. For a square numbered cyclically, add the two diagonal pairs to that upward family. The resulting coefficient sum is
$$
 b+\sum_{\{i,j\}\ {\rm edge}} b_{ij}-\sum_i t_i .
$$
It also equals $-G$ at the desired values since $W(V)=2$ and $G=2\sqrt2-2$. Thus $9e\ge G$ here. These lower bounds persist for averages of the proposed scores after basis optimization because (3) and both inequalities are linear in the label values.

## Sharpness of the approximation bounds

* **Unit square.** Set $e=G/9$. Use singleton coefficients $1-\sqrt2/2+2e$, edge-pair coefficients $\sqrt2-1-4e$, diagonal-pair coefficients $-2e$, all triple coefficients zero, and $c_V=4e$. The only negative terms are the two diagonal pairs, covered by $c_V$ in every upward closed family. The errors in (3) are $+e$ on the whole square and its edges and $-e$ on triples and diagonals.
* **Regular tetrahedron of side one.** Let $w=3\arccos(-1/3)/\pi$, $G=6-3w$, $e=G/17$. Take all singleton coefficients $w-3/2+2e$, all pair coefficients $2-w-4e$, and the rest zero. These are nonnegative. The errors are $+e$ on the quadruple and pairs and $-e$ on triples.

For the tetrahedron formula, in three dimensions the normalization gives $W=\pi^{-1}\int_{S^2} h_K(u)\,du$ with $h_K$ the support function of the convex hull. On each vertex normal cone the spherical Laplacian of $h_K$ is $-2h_K$. Integrating there and summing, the two outward derivatives along each separating arc sum to minus the length of the corresponding edge. Hence $W$ is the sum of edge lengths times exterior dihedral angles divided by $2\pi$. All six edges here have angle $\arccos(-1/3)$.

## A nonlinear attempt at infinity

At infinity even a pointwise infimum of arbitrary many such concave scores cannot work. In a fixed format set
$$
 P(T)=\inf_{B\ {\rm orthonormal}}\max_q
 \left\{\inf_{\alpha}\sum_S c^\alpha_S h(q_S)
 +\tfrac\lambda2 h(q)+\lambda\sum_e q_e\log|t_e|\right\},
$$
assuming the inner score is finite and each coefficient list separately satisfies (1). Products are grouped at each site. Pad every tensor below with product spectators so that all have the same local dimensions. A common format of eight dimensions per site suffices. Invariance under adding product spectators is necessary for the desired laws.

For a multiset $\mathcal L$ of binary labels on sets of size at least two, let $X$ be the measurement outcomes in an arbitrary product orthonormal basis on the normalized product of these labels. Write $m(S)$ for the number of labels touching $S$. Then
$$
 S\longmapsto h(X_S)-m(S)\log2
$$
is nonnegative and increasing. To prove this, condition on outcomes on $S$ and add a single site $i\notin S$. Every label touching $i$ but avoiding $S$ is still untouched and independent of the postmeasurement state of the labels meeting $S$. Tracing out the other sites gives at $i$ a tensor product of maximally mixed qubits on the untouched labels there and an arbitrary density matrix. Thus no conditional outcome probability exceeds $2^{-[m(S\cup\{i\})-m(S)]}$, even in a basis mixing all qubits at $i$. The conditional Shannon entropy is at least the negative log of that bound, as required.

In the optimizing formula test the squared-entry law. The two coefficient-related terms sum to $\lambda\log\|T\|_F$. For the unnormalized product $T$ of the labels, (2) now implies
$$
 \frac{P(T)}{\log2}\ \ge\
 \inf_\alpha\sum_{I\in\mathcal L} b_I^\alpha
 +\tfrac\lambda2 |\mathcal L|.
$$
For a single label the displayed basis attains this bound. Hence exact single-label prices imply $b_I^\alpha\ge W(I)$ for every $\alpha$ and $I$. Choose a perfect matching $M$ of largest total Euclidean length $d(M)$, and let $E$ be the four other pairs. Since the three matchings partition all six pairs, $d(M)-W(V)\ge G/3>0$. Apply (1) to the sets of size at least three together with the two pairs in $M$. The same identity used on the square gives, for every list,
$$
 b_V^\alpha+\sum_{e\in E} b_e^\alpha
 \ \ge\ \sum_{i\in V} b_{V\setminus\{i\}}^\alpha
 \ \ge\ \sum_{i<j} d_{ij}.
$$
Take one full shared label and one wire on each pair in $E$. Each site has three qubits. The product exceeds the required additive value by **at least $(d(M)-W(V))\log2$**. On the unit square the matching consists of the diagonals. On the regular tetrahedron any matching works.

This test also works for a single score. If only the total entropy score including $\delta h(q)$ is concave, where $\delta=\lambda/2$, and the displayed basis is required to attain the optimum on every label, substituting total coefficients into (4) instead gives the necessary condition $\delta\ge G$. No conclusion in that larger class is drawn without the diagonal optimality assumption.

## Scope and next test

The obstruction goes beyond the [independent cut-average counterexample](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) by allowing a single common law and arbitrary signed subset coefficients. It concerns classical marginal entropies. The [failure of non-singleton lower quantum functionals, Botero et al., Theorem 3.14](https://arxiv.org/pdf/2604.18283) concerns a different common-filter optimization.

The theorem leaves more general nonlinear objectives, auxiliary optimization variables, and constructions using information beyond a classical law open. It does not contradict the adelic existence theorem. A further test is whether the product argument for infima survives over arbitrary global or residue bases. Uniformity of the support law alone does not force uniform singleton marginals, and the proof by density matrices specifically uses orthonormality.

[Exact checks](checks/four_site_checks.py) use rational coefficient comparisons in the geometry parameters, enumerate all upward closed families and verify the binary support witness in small residue fields. They provide finite consistency checks. The universal results above are paper proofs. No priority claim is intended.
