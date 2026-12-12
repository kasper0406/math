# Finite-place transitions from one rational polyhedron

Consider the [joint-law price](paper.pdf) at a finite place above the rational prime $\ell$, allowing all finite extensions as in that definition. Use natural logs and $|\ell|_v=\ell^{-1}$. Scale a nonzero tensor to $F_v=1$, or equivalently study $R_T(\lambda)=P_v(T;\lambda)-\lambda\log F_v(T)$. Put $\beta=\lambda\log\ell$. Restrict active legs ($a_i>0$) to their flattening images with the induced norm as in [the dual formula](paper.pdf), with dimensions $d_i$. All remaining legs form one passive coefficient space. With no active legs the normalized price is zero. The following works for any finite list of positive singleton weights on the active legs.

**Result.** There is a compact rational polytope $D_T$ of lists of sorted probabilities and a convex rational piecewise affine cost $J_T$ on it such that
$$
 \boxed{\quad R_T(\lambda)=\max_{p\in D_T}\left\{A(p)-\beta J_T(p)\right\},
 \qquad A(p)=\sum_i a_i h(p_i).\quad} \tag{1}
$$
The cost is in units of $\log\ell$. Neither $D_T$ nor $J_T$ depends on the magnitudes of the positive arms. They encode all positive parameters at once.

* The optimizer is unique. The price has a Lipschitz first derivative, including the right derivative at zero. There are finitely many analytic regimes, with a bound on their number depending only on the format. This refers to optimized spectra and active faces. There is no assertion of a finite list of optimizing bases.
* If $a_i=b r_i$ for a common $b>0$ and positive rational $r_i$, then $\exp(R_T/b)$ is semialgebraic over $\mathbb Q$ in $z=\ell^{-\lambda/b}$. In particular the breakpoints in $z$ are real algebraic. With algebraic input, specified finite place and rational ratios, all-parameter additivity for a **fixed pair** is decidable in principle.
* At infinity in $\lambda$, commensurable arms give either a plateau or a convergent expansion with a strictly positive leading correction of the form $c z^\alpha$, $\alpha>0$ rational. The [plateau criterion](plateau.md) tells which case occurs.

This is a finite description by polyhedra and entropy. Even a single binary example rules out replacing it by a fixed positive scalar exponential sum, as [shown earlier](paper.pdf).

## 1. Build a single convex polyhedron

For auxiliary norms $N_i$ on the active legs, use simultaneous orthogonal bases with the reference norms, whose reference lengths are one. Write the new lengths as $\exp((\log\ell)x_{ij})$, so the $x_{ij}$ are dimensionless. Sort each list in **decreasing** order and center it to sum zero by a scalar shift. Write $y=(\log F_N(T))/\log\ell$. The dual formula becomes the infimum of
$$
 G_\beta(x,y)=\beta y+\sum_i a_i\log\sum_j \exp(-\beta x_{ij}/a_i). \tag{2}
$$
Passive entries use the reference norm. For an ordered integral isometric basis and coefficients $t_e$ in it, put $c_e=-\log|t_e|_v/\log\ell$ on nonzero entries. Equivalently, $y=\max_e(\sum_i x_{i,e_i}-c_e)$.

Take all attainable $(x',y')$ over all finite extensions. Enlarge the set by allowing $y\ge y'$ and every decreasing centered $x_i$ that **majorizes** $x'_i$, meaning every initial partial sum is at least the corresponding old sum. Then take the closure. Call the result $K_T$. The enlargement preserves the infimum in (2) by convexity and permutation symmetry of each penalty.

**Convexity.** Work over a common extension. Interpolate the two endpoints' auxiliary norms linearly in log lengths in a basis splitting the two norms, which need not split the reference norm. The resulting $y$ is convex along the path. On each leg the sum of the $k$ largest $x_{ij}$ is the log operator norm in units of $\log\ell$ on the $k$th exterior power of the identity from the reference space to the auxiliary space. In the chosen bases the operator norm is the maximum of absolute minors times the respective length products, so its log is convex. The full determinant gives equality for $k=d_i$. Thus the interpolated lists are majorized by the straight-line interpolation of the lists and remain centered. The enlarged set contains the straight segment, also for enlarged endpoints, and convexity survives closure.

**Rational polyhedrality.** One can obtain the valuation sets by tropicalization, by the fundamental theorem of tropical geometry. Here is a direct elimination argument which also explains uniformity in the tensor. Work over the algebraic closure of the local field with its extended valuation. Its points over any finite tuple of variables are defined over finite extensions and the value group in our units is $\mathbb Q$. Split transformed tensors into their finitely many possible zero patterns. For a fixed pattern take nonzero variables $u_e$ on the remaining entries. Ask for integral matrices of determinant a unit, one per active leg, giving the specified zeros and
$\operatorname{val}(t_e)=\operatorname{val}(u_e)$ elsewhere. This is a valued-field formula. The matrices may act directly on the tensor since the isometry group is closed under inversion.

By [Robinson's quantifier elimination, Marker, Theorem 4.4](https://homepages.math.uic.edu/~marker/valued_fields.pdf#page=37), this is a Boolean combination of polynomial zero tests and valuation comparisons in the $u_e$ and the parameters. Its truth depends only on the valuations of the $u_e$. For any fixed list of rational valuations, choose their unit parts generically. Each nonzero polynomial then has valuation the minimum of its monomial valuations, since the nonzero initial polynomials can simultaneously avoid zero on the torus of the infinite residue field. Specialize parameters first, removing identically zero coefficients. It follows that the lists of possible $c_e$ are finite unions of rational polyhedral cells on rational points. Closures are obtained by taking the closed cells of the nonempty pieces. The same quantifier elimination with the entries of $T$ as parameters gives a fixed finite formula in each format, independent of prime and tensor. Only the vanishing and the valuations of finitely many parameter polynomials enter.

Real log lengths are allowed. The map $(x,c)\mapsto (x,\max_e(\sum_i x_{i,e_i}-c_e))$ is continuous piecewise linear at fixed support, so replacing cost cells by their closures before enlarging gives the same final closure. Indeed a sequence converging to a cost vector can be used at fixed $x$, raising the target $y$ by a vanishing amount if needed. The enlargement and projection are linear conditions on each piece. Projections of closed polyhedra are closed polyhedra. Thus $K_T$ is a finite union of rational polyhedra, and it is convex and closed. It is a single rational polyhedron, for example by taking the closed convex hull of all the pieces via their vertices and rays.

**Attainment in $K_T$.** For each leg the largest absolute full-row minor of its flattening is a positive constant under isometries and extensions, by Cauchy–Binet in both directions. Each row therefore contains an entry of cost bounded by a fixed constant $C$ independent of the basis. For attainable points put $m'_i=\min_j x'_{ij}$. Then
$$
 y'-\sum_i m'_i\ \ge\ \max_i(\max_j x'_{ij}-m'_i)-C
$$
by testing a row with largest $x'_{ij}$. At enlarged points $m_i\le m'_i$ and $G_\beta\ge\beta(y-\sum_i m_i)$. A bounded sublevel thus bounds the original ranges, the nonnegative differences $m'_i-m_i$, and $y-y'$. Centering bounds every coordinate. These bounds persist on taking closure, or by approximating from a slightly larger sublevel. Hence the minimum exists for $\beta>0$. It is unique by strict convexity in the centered lengths and strict increase in $y$. This assertion concerns the closed polyhedron, without requiring an attaining basis over a single finite extension.

## 2. Dual cost and the optimizer

Use probability lists $p_i$ in **increasing** order. Define
$$
 J_T(p)=\sup_{(x,y)\in K_T}\left(\sum_i\langle p_i,x_i\rangle-y\right),
 \qquad D_T=\{p:J_T(p)<\infty\}.
$$
This sign convention makes majorizing $x_i$ decrease the pairing, by partial summation. The point $(0,0)$ gives $J_T\ge0$. The finite family of recession rays gives linear inequalities for finiteness, and where finite the value is the maximum of the affine tests from the finitely many vertices. There is no lineality, by the bounded sublevels and sorted centered cone. Thus $D_T$ is a compact rational polytope, and $J_T$ is convex, rational piecewise affine and Lipschitz on it.

For all $p\in D_T$, Gibbs' inequality gives $G_\beta(x,y)\ge A(p)-\beta J_T(p)$. At the minimizer of (2) put
$$
 p_{ij}=\frac{\exp(-\beta x_{ij}/a_i)}{\sum_k\exp(-\beta x_{ik}/a_i)} .
$$
This is an increasing probability list. The gradient of $G_\beta$ is $\beta(-p,1)$, so first-order optimality over $K_T$ says exactly that this $(x,y)$ attains $J_T(p)$. Both inequalities are equalities, proving (1). In particular $D_T$ contains an everywhere positive list.

**A basis interpretation.** Equivalently, $J_T(p)$ is the supremum over all ordered integral isometric bases in all finite extensions of
$$
 \min_{q}\left\{\sum_e q_e c_e\ :\
 \sum_{j=1}^k q_i(j)\ge\sum_{j=1}^k p_i(j)
 \quad\text{for all active }i\text{ and }k\right\}. \tag{3}
$$
Here $q$ is a probability law on nonzero entries, with $+\infty$ for infeasibility. One may omit enlargement and closure in a linear supremum with these sorted probabilities. At fixed basis, dualize the prefix inequalities with nonnegative multipliers $x_{ik}-x_{i,k+1}$. These give all decreasing lists modulo constants, yielding exactly $\sup_x(p\cdot x-y)$ by finite linear programming duality.

**Matrices.** A binary wire of Smith costs $0=c_1\le\cdots\le c_d$ has an optimal probability on its diagonal proportional to $\exp(-\beta c_j/w)$ in the usual **decreasing** order, with $w$ the wire distance. The ordered lists above reverse these coordinates on each endpoint. Equation (1) gives the familiar $w\log\sum_j\exp(-\beta c_j/w)$ since it equals the original price. The higher-order object allows switching between different linear cost constraints as the parameter changes.

## 3. Finitely many analytic regimes

Let $p(\beta)$ maximize (1) and write $f(\beta)=R_T(\beta/\log\ell)$. Entropy is strictly concave in the list and the cost is convex, giving uniqueness even at $\beta=0$ by continuous extension. At every finite $\beta\ge0$ the optimal probabilities are positive. Otherwise mixing in an everywhere positive feasible list gives an entropy gain of order $-t\log t$ and costs only $O(t)$. The optimizer is continuous by compactness, and taking difference quotients between the two optimal lists gives
$$
 f'(\beta)=-J_T(p(\beta)).
$$
This includes the right derivative at zero. In fact $p$ and $f'$ are globally Lipschitz on $[0,\infty)$. For the Euclidean norm take $m=\min_i a_i>0$ and let $L$ be a Lipschitz constant of $J_T$ on $D_T$. The objective at each parameter is $m$-strongly concave by the diagonal entropy Hessian. Comparing the two optimal values at $s,t$ with the other optimizer and adding gives
$$
 m\|p(s)-p(t)\|^2\le |s-t|\,L\|p(s)-p(t)\|.
$$
Thus $L/m$ and $L^2/m$ are valid respective constants.

Cut the epigraph of $J_T$ off at a rational height strictly larger than its maximum on $D_T$. The points $(p(\beta),J_T(p(\beta)))$ belong to its lower faces where the cost is affine. Their graph, each face-membership predicate and the optimum value are definable in the real exponential field, since (1) is a first-order maximization on a polytope. By [Wilkie's o-minimality theorem, Theorem 5.2](https://smf.emath.fr/system/files/2017-08/smf_ast_326_131-142.pdf#page=10), each such predicate holds on a finite union of points and intervals. Thus only finitely many regimes occur on the entire half-line. The same holds for faces of $K_T$ visited by $(x,y)$ and for ties between coordinates. Uniform finiteness follows from o-minimal cell decomposition with parameters. Indeed the elimination step had only finitely many linear templates for fixed format, with finitely many real offsets, and all later optimizations and face tests are definable uniformly in those offsets and the arms. Equivalently stratify by which defining inequalities are tight, allowing redundant cuts. This gives a format-dependent bound, without a practical size estimate.

On an open interval where the optimal point lies in the relative interior of one lower face, write $J_T(p)=l(p)$ there. On the affine span of its projection the tangential gradient of $A-\beta l$ vanishes. The tangential Hessian of $A$ is negative definite by positivity. The analytic implicit function theorem gives real analyticity of the optimizer and the price. Each such branch extends analytically through each finite endpoint as a local solution on that same affine span, since the limiting probabilities there are positive and the stationary equations persist. The optimal branch may switch. In particular there is a convergent right expansion at zero. Differentiating stationarity along the interval gives
$$
 f''(\beta)=\sum_{i,j}a_i\,\frac{(p'_{ij}(\beta))^2}{p_{ij}(\beta)} .
$$
A constant optimizer gives a linear price there. If the second derivative vanishes at one interior point, the projected gradient of $l$ vanishes and stationarity forces a constant optimizer throughout the interval. Thus every other regime is strictly convex.

**A second-order invariant.** In units of $\beta$, $f''(0+)$ exists by the right analytic expansion. The [filtered product theorem](paper.pdf) gives exact additivity of this curvature and of every coefficient of the right-hand Taylor series at zero by differentiating the price identity. On a diagonal wire it is the variance of the finite Smith valuations under the uniform law divided by $w$, by differentiating the wire formula. For example $(0,0,2)$ and $(0,1,1)$ have the same initial value and first derivative but curvatures $8/(9w)$ and $2/(9w)$.

## 4. Algebraic transitions and exact decisions

Suppose $a_i=b r_i$ for $b>0$, $r_i\in\mathbb Q_{>0}$, and set $z=\exp(-\beta/b)$. For $0<z<1$ put
$$
 u_{ij}=z^{x_{ij}/r_i},\qquad v=z^{-y}.
$$
The following finite conditions are semialgebraic over $\mathbb Q$.

1. Choose a face of $K_T$ and require $(x,y)$ to lie in its relative interior. Each rational linear condition becomes a monomial condition on the positive $u_{ij},v,z$ after exponentiating base $z$, reversing inequalities and clearing rational powers.
2. Put $p_{ij}=u_{ij}/\sum_k u_{ik}$. Require $(-p,1)$ to be minimized as a linear functional on the chosen face of $K_T$. This is a fixed rational polyhedral cone condition on $(-p,1)$, obtained from the active constraints or by testing the vertices and rays. This step uses first-order optimality for (2).
3. Return
$$
 \exp(R_T/b)=v\prod_i\left(\sum_j u_{ij}\right)^{r_i}.
$$

Conversely every solution recovers the optimal point by taking logs. Real quantifier elimination yields a semialgebraic graph, and the face and tie transitions have real algebraic $z$-coordinates. Near $z=0$ a bounded one-variable semialgebraic function is either constant or follows an algebraic branch with a convergent Puiseux expansion. Indeed its graph is contained in the zero set of a nonzero polynomial by a quantifier-free description and empty interior, and only finitely many branches and switches occur. Apply [Newton–Puiseux theory](https://algo.inria.fr/flajolet/Publications/ch4567.pdf#page=199) and take the logarithm about the positive limiting value. Monotonicity then fixes the positive sign of the first nonzero correction.

For exact algebraic coefficients and a specified finite place, ordinary polynomial arithmetic and valuations are effective. The valued-field elimination above is effective even by enumeration of formal proofs of quantifier-free equivalents in recursively axiomatized ACVF, treating coefficients as parameters. Polyhedral operations here are rational. [Real quantifier elimination](https://arxiv.org/abs/1409.1534) completes the decision procedure. This gives no claim of efficient complexity. It also provides no finite algorithm for recovering the input from an oracle supplying only a fixed finite precision.

**The joins can really be nonanalytic.** For the binary family $100+010+001+c\,111$ with $0<|c|_v\le1$ with all three arms $b$, put $m=-\log|4c|_v/\log\ell>0$ and $v=z^{m/2}$. Its one-probabilities are $\max(1/3,v/(1+v))$, and substitution gives
$$
 \exp(R_T/b)=
 \begin{cases}
 (1+v)^3/v & v\ge 1/2,\\
 27/4 & v\le 1/2.
 \end{cases}
$$
To check this application of Section 9 of the [paper](paper.pdf), take $s^2=c$ and the basis $(e_0+s e_1,2s e_1)$. After multiplying by $2s$, the entries with one, two or three ones are $1,-1,1$. If $v<1/2$, replace $2s$ in the second basis vector and the normalization by a scalar of absolute value $2^{-b/\lambda}$. The resulting reduction consists of singletons alone, just as in that proof. The first derivatives in $v$ agree at the join but the second derivatives there are $18$ and $0$. Thus $C^1$ cannot be replaced by $C^2$ in general. For direct sums with separate labels, the cube roots of these exponentiated values add by the block rule at scale $3b$ after equal norm normalization. At the inert place over $3$, take two blocks with $c=3^2$ and $c=3^4$. Their direct sum has two genuine transitions at $z=1/2$ and $z=1/\sqrt{2}$, since the nonzero second-derivative jump at each join persists under the positive smooth block rule. Taking more distinct exponents gives arbitrarily many transitions as the format grows.

## 5. Spectra on sums and products

The optimal probability lists themselves encode extra information. For a fully labelled sum of blocks with equal coefficient norms, let $p_i^{(t)}$ be the optimal lists of the blocks and $\pi_t=\exp((R_t-R_{\rm sum})/W)$, where $W=\sum_i a_i$. These are probabilities by the [block law](paper.pdf). The optimal list of the sum on each active leg is the sorted concatenation of the $\pi_t p_i^{(t)}$.

Indeed let $Z_{it}=\sum_j\exp(-\beta x_{ij}^{(t)}/a_i)$ at the centered block optimum. Shift all lengths on that block of leg $i$ by $(a_i/\beta)\log(Z_{it}/\pi_t)$. This gives the proposed probabilities and brings all block log tensor norms to $(R_t-W\log\pi_t)/\beta=R_{\rm sum}/\beta$. Recenter each full leg, which preserves the objective. For optima in the closure, approximate by attainable lengths. Such an approximation exists because a minimizing sequence has bounded lengths by coercivity and any cluster point is the unique optimum. The combined point thus lies in the sum polyhedron and is optimal by the block law. Uniqueness gives the result.

For $T,U$ at the same place with the same arms take the two optimal lists $p,q$ at one $\beta>0$. Let $r_i$ be the sorted coordinate products $p_i\otimes q_i$. The sum of centered log lengths on each grouped coordinate, sorted decreasingly, and the sum of the two log tensor norms give a point in $K_{T\otimes U}$. To see this even for limiting or enlarged endpoints, take common finite extensions, use products of bases and then take limits. Majorization is preserved under pairwise sums of lists followed by sorting, since a doubly stochastic change on each factor induces their Kronecker product on the pair list. Discarding passive coordinates is unnecessary since the passive maximum norm multiplies.

At this product point (2) adds, and its gradient uses precisely $r$. Convex optimality therefore gives
$$
 J_{T\otimes U}(r)\ \ge\ J_T(p)+J_U(q),
 \quad\text{with equality exactly when}\quad
 R_{T\otimes U}=R_T+R_U .
$$
Indeed the product point gives the right-hand side in the supremum defining the left-hand side. It is optimal for the grouped price exactly when it also attains that supremum. The [filtered product theorem](paper.pdf) supplies equality for every parameter, so the grouped optimal probability lists are exactly $r$. This proves equality of the polyhedral costs at those optimizers. No assertion is made for arbitrary prescribed probabilities. For commensurable arms the universal test over $0<z<1$ is just equality of one semialgebraic graph with the pointwise product of two others, decidable by real quantifier elimination. This argument by itself gives a fixed-input criterion for additivity.

## Context and checks

The geometric input is the local norm dual and geodesic argument of [the proof appendix](paper.pdf). The valuation elimination is related to [Gubler's tropicalization framework](https://arxiv.org/abs/1108.6126). For polynomial descriptions of entropy regularization under linear constraints compare [Sturmfels, Telen, Vialard and von Renesse](https://arxiv.org/abs/2202.01571). Their work concerns toric geometry of entropic regularization. Here the residue-field elimination and the sorted majorization constraints precede the entropy optimization. No priority claim is made.

Run `python3 checks/transition_checks.py` for exact illustrative checks of the commensurable-arm algebra and threshold matching. The script tests special cases with known formulas. It does not implement general quantifier elimination. The general results above are paper arguments.
