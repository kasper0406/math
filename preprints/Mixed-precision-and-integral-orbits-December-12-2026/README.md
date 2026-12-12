# Arithmetic capacity and mixed precision in bilinear formulas

AI-assisted research note, 12 December 2026. Paper proof for review. No Lean verification.

The [earlier matrix multiplication note](../Rank-and-growth-in-matrix-multiplication-December-12-2026/paper.pdf) rounds only the products, at a common precision. This note allows different product precisions, shared approximate encoders, and conditionally unbiased decoding. It gives a two-sided estimate for absolute error on [integral frame orbits](integer-followup.md). An entropy inequality constrains how coefficient growth can be distributed among the products.

All entropies and logs are natural unless a base is displayed. The number of fraction bits is always in base two. A precision budget below charges product precision only. It places no resource cost on additions or exact coefficients.

## 1. A law on the products constrained by a marginal

Let $S=\sum_{t=1}^R x_t\otimes y_t\otimes z_t$ be an exact decomposition with nonzero terms. Write $g_t=\|x_t\|_2\|y_t\|_2\|z_t\|_2$. Choose one leg with flattening rank $d$. Let $p$ be any positive decreasing probability vector of length $d$, allowing ties, and pad it with zeros to $R\ge d$. Write $\mu\prec p$ if $\mu$ is a convex combination of permutations of $p$. This is a more restrictive condition than merely summing to one. For example, when $p$ is uniform on $d$ coordinates each $\mu_t\le 1/d$.

**Claim.** For any real number $C_\infty(S)$ satisfying (2) below,
$$
 \boxed{\quad C_\infty(S)+\tfrac12 h(p)
 \le \max_{\mu\prec p}\sum_t\mu_t\log(g_t/\mu_t).\quad} \tag{1}
$$
The right side is at most $\log\Gamma$, where $\Gamma=\sum_tg_t$. If $(g_t/\Gamma)_t\prec p$, equality with $\log\Gamma$ holds by Gibbs' inequality. Otherwise (1) retains information about how concentrated the summands can be.

### Proof

Let $\sigma_j$ be the positive singular values in decreasing order of this flattening $M$ of $S$. Our hypothesis is
$$
 C_\infty(S)\le \tfrac12 h(p)+\sum_{j=1}^d p_j\log\sigma_j. \tag{2}
$$
For uniform $p$, the right side is half the log of $d$ plus the log geometric mean of the positive singular values. The [row-volume estimate](integer-followup.md) below gives such a bound directly for integral frames.

Next let $r_t$ be arbitrary real numbers. Factor $M=X\operatorname{diag}(e^{r_t})Y^*$ using the unit directions of the flattened summands, with both column lengths $\sqrt{g_t e^{-r_t}}$. Conjugate the column on the right as needed over $\mathbb C$. Both squared Frobenius norms equal $Z=\sum_tg_t e^{-r_t}$. Submultiplicativity of the exterior operator norms gives the prefix inequalities for log singular values of $M$ against the sum of those of $X$, the diagonal, and $Y^*$. Applying the decreasing weights $p_j$ to the first $d$ positions and using Gibbs' inequality on the squared singular values of each outer matrix gives
$$
 \sum_j p_j\log\sigma_j
 \le \log Z-h(p)+\max_{\mu\prec p}\sum_t\mu_t r_t .
$$
Take the maximizer $\mu^*$ of the right side of (1). It is positive, since the uniform vector is feasible and mixing toward it would improve a boundary point by the entropy term. Set $r_t=\log(g_t/\mu_t^*)$. Then $Z=1$, and the first variation at $\mu^*$ shows that $\mu^*$ maximizes $\sum_t\mu_t r_t$ over this same set. Combine with (2) to prove (1).

### A way to obtain (2) from local filters

Restrict all spaces to the flattening images. For positive definite filters $G_i$ set $V=(\bigotimes_i G_i)S$, and let $\rho_i$ be the reduced density matrices of the normalized $V$. Put
$$
 C_\infty(S)=\log\|V\|_F-\sum_i\operatorname{tr}(\rho_i\log G_i).
$$
Choose $p$ to be the decreasing spectrum of the selected $\rho_i$. Along $V(t)=(\bigotimes_j G_j^{-t})V$, let $\sigma_\ell(t)$ be the decreasing singular values of this flattening. The function $f(t)=\sum_\ell p_\ell\log\sigma_\ell(t)$ is convex. Each prefix sum of the log singular values is the log operator norm of an exterior power of the flattening. It is convex by the three-lines theorem since imaginary powers on both sides act unitarily. Apply summation by parts. Gibbs' inequality gives $f(t)\le\log\|V(t)\|_F-h(p)/2$ with equality at zero. The smooth upper bound touches a convex function at this interior point, so $f'(0)=-\sum_j\operatorname{tr}(\rho_j\log G_j)$ by differentiation. Hence $f(1)\ge f(0)+f'(0)=C_\infty(S)-h(p)/2$, proving (2).

### Precision and the arithmetic invariant

Fix the maximizing $\mu=\mu^*$ in (1). For arbitrary product precisions $b_t$ put $\bar b_\mu=\sum_t\mu_t b_t$ and $\Phi_b=\sum_t g_t^2 2^{-2b_t}$. Jensen's inequality for $\log(\Phi_b)$ with weights $\mu$ gives
$$
 \boxed{\quad \Phi_b\ge
    \exp\big(2 C_\infty(S)+h(p)-h(\mu)\big)\,2^{-2\bar b_\mu}.\quad} \tag{3}
$$
The same $\mu$ works for every precision assignment. If $p$ is uniform on $d=R$ entries, $\mu$ is forced to be uniform. More generally the entropy term records the cost of spreading information across more products.

For the next sections one can also use the simpler estimate
$$
 \Phi_b\ge \Gamma^2 e^{-h(w)}2^{-2\bar b_w},\qquad w_t=g_t/\Gamma, \tag{4}
$$
directly by Jensen. The two estimates address different budgets. In particular (3) can control an ordinary mean even if a few $g_t$ dominate.

## 2. A mixed-precision rounding bound

Take real inputs and an exact bilinear map $S(X,Y)=\sum_t\langle x_t,X\rangle\langle y_t,Y\rangle z_t$. Let $U,V$ be independent input vectors with second-moment matrices $\kappa_X I,\kappa_Y I$ and positive $\kappa_X,\kappa_Y$. Choose integers $3\le b_t\le P$, fixed before seeing the inputs. Independently of each other and of $U,V$ choose $\alpha,\beta$ uniformly on
$$
 \{1+j2^{-P}:0\le j<2^{P-2}\}.
$$
Run the algorithm on $\alpha U,\beta V$. The distribution is common to all terms and all assignments of the $b_t$.

* On the first side an encoder computes $\widehat x_t$ from $\alpha U$ and a seed independent of the inputs and scales. The other side computes $\widehat y_t$ from $\beta V$ and such a seed. Shared intermediates within each side and a common seed are allowed. The two sides have no access to the other input. The encoders may be biased.
* For $h_t=2^{-b_t}$ assume
$$
 \mathbb E|\widehat x_t-\alpha\langle x_t,U\rangle|^2
 \le (h_t/8192)\,\kappa_X\|x_t\|^2
$$
and the analogous estimate on the other side. The expectation includes the random scale.
* Given the inputs, scales and encoder randomness, the exact encoded products $\widehat x_t\widehat y_t$ are rounded independently to adjacent binary numbers with $b_t$ fraction bits and unbounded exponents. Each rounding preserves its conditional mean. Call the results $Z_t$. Given all preceding data and $Z_t$, the decoder has conditional expectation $\sum_t Z_t z_t$. Exact decoding qualifies, as do linear circuits with each operation conditionally unbiased and finite second moments.

**Theorem.** Under these assumptions the final output $\widehat S$ satisfies
$$
 \boxed{\quad
 \mathbb E\left\|\frac{\widehat S}{\alpha\beta}-S(U,V)\right\|_2^2
 \ge \frac{\kappa_X\kappa_Y}{128^2}\,\Phi_b .
 \quad} \tag{5}
$$

### Why sharing does not defeat this estimate

Condition on all data before product rounding. The variance from the fresh product roundings contributes at least
$\sum_t\|z_t\|^2\operatorname{Var}(Z_t\mid\text{data})/(\alpha\beta)^2$
to the conditional mean squared error. The squared error of the conditional mean and the extra decoder variance are nonnegative. It remains to lower-bound this expression one product at a time.

Fix a term. Suppress $t$ and put $x=\langle x_t,U\rangle$, $y=\langle y_t,V\rangle$, $b=b_t$, $h=2^{-b}$ and $u=2^{-\lceil(b+3)/2\rceil}$. Then $u^2/h$ is $1/8$ or $1/16$, and $u$ is a free bit in each input scale. Freeze every scale bit except this one on each side. With the same encoder seed at all four corners, the possible encoder values are $\xi_i,\eta_j$ at $\alpha_i=\alpha_0+iu,\beta_j=\beta_0+ju$ for $i,j\in\{0,1\}$. This coupling computes the four conditional expectations with correct marginals. It need not use the same free bit for different terms.

Call the rectangle good if both errors on each side are at most $u|x|/8$ and $u|y|/8$ respectively. On a good rectangle with $xy\ne0$, choose $l$ with $a=|xy|2^{-l}\in[1,2)$ and set
$$
 W_{ij}=\operatorname{sign}(xy)\,2^{-l}\xi_i\eta_j,\qquad d=h/2.
$$
All four magnitudes lie in $[1/2,4)$ since $u\le1/8$. Thus all rounding endpoints in this normalization lie on the grid $d\mathbb Z$. The mixed difference factors, and
$$
 \frac{W_{11}-W_{10}-W_{01}+W_{00}}{d}
 =\frac{\operatorname{sign}(xy)2^{-l}(\xi_1-\xi_0)(\eta_1-\eta_0)}d
 \in [9/128,25/32].
$$
Indeed each difference divided by the corresponding exact increment $ux$ or $uy$ is in $[3/4,5/4]$. The mixed difference in grid units is at least $1/16$ from every integer. Consequently the sum of the four distances to the nearer rounding endpoints in grid units is at least $1/16$. The farther endpoint has distance at least $1/2$ in those units. At exact grid points use an adjacent float as the farther endpoint.

The variance of adjacent unbiased rounding is the product of the distances to the endpoints. Its average on the four normalized products is therefore at least $d^2/128=h^2/512$. Restoring scale and dividing by $(\alpha_i\beta_j)^2$ gives a lower bound $h^2 x^2 y^2/8192$ since $a^2(\alpha_i\beta_j)^2<16$.

Finally good rectangles retain at least half the $x^2 y^2$ mass. On a bad first side $x^2$ is at most $64/u^2$ times the sum of its two squared errors. Their expected sum is twice the original mean squared encoder error. Multiplying by $y^2$ preserves the bound with a factor $\mathbb E y^2$ by independence. Adding the second side costs a fraction at most $256h/(8192 u^2)\le1/2$ of the total mass. This proves (5).

### Sufficient condition for ordinary linear encoders

For each encoded scalar suppose its computation, unfolded as a tree, has depth at most $L$ including scalar multiplications. At every addition or subtraction the two inputs depend on disjoint input coordinates. Exact zero inputs are harmless. Use exact coefficients and fresh, conditionally unbiased stochastic rounding at each operation with spacing parameter at most $h_t$. Nodes can be reused by other encoded scalars.

For each scalar with coefficient vector $a$ the error second moment is at most
$$
 (5/4)^2\kappa_X\|a\|^2\left((1+h_t^2/4)^L-1\right).
$$
To see this, condition on the input. All node errors have zero mean, and disjoint subtrees have uncorrelated propagated errors by fresh unbiased rounding. On averaging, the ideal squared norms of disjoint inputs add by the isotropic second moment. Each local rounding adds conditional variance at most $h_t^2/4$ times its exact pre-rounding square. Induct on depth, with deterministic scalar multiplication rescaling both the ideal and propagated squares. For example $Lh_t\le 1/8192$ suffices for the stated encoder hypothesis, using $(1+h_t^2/4)^L-1\le Lh_t^2/2$ in that range. The numerical constant is conservative. This does not cover arbitrary encoder circuits with large internal cancellation.

## 3. Two consequences

**Matrix multiplication.** Take $U,V$ independent uniform signed permutation matrices of side $n$, flattening each into a vector. Then $\kappa_X=\kappa_Y=1/n$ and $\|UV\|_F^2=n$. With $\varepsilon$ the root mean square of the relative Frobenius error we obtain, using (4) and $\Gamma\ge n^3$,
$$
 \varepsilon\ge \frac{\Gamma e^{-h(w)/2}2^{-\bar b_w}}{128 n^{3/2}}
 \ge \frac{2^{-\bar b_w}}{128}\sqrt{\frac{n^3}{R}}.
$$
At $R=n^{9/4+o(1)}$ this requires $\bar b_w\ge(3/8-o(1))\log_2 n+\log_2(1/\varepsilon)-7$. It is a growth-weighted mean over products. A bound on the ordinary mean does not follow here. Some fixed pair of inputs meets the lower bound in conditional RMS over the algorithm randomness. The inputs have condition number one and are exactly representable at precision $P$.

**Integral frames.** Use the [real frames](integer-followup.md#mixed-grouped-powers) with $k$ parameters $m_1,\ldots,m_k$, after the odd-parameter corrections. Write
$$
 r=2^k,\qquad N=4^k,\qquad s=\prod_j\frac{1+m_j^2}{\gcd(2,1+m_j^2)}.
$$
The frame tensor is $\sum_j u_j\otimes e_j\otimes e_j$, with $r$ outputs and inputs of lengths $N,N$. Its rank is $N$. For each input leg (2) holds with uniform $p$ and $C_\infty(S)=\tfrac12\log(Ns)-\log D$ by the [row-volume bound](integer-followup.md) whenever $DS$ is integral and $S$ belongs to the complex orbit. Thus $\Gamma\ge N\sqrt{s}/D$ for every real representative $S$ in its complex orbit with $DS$ integral. The orbit note also proves this directly.

Take $U,V$ with independent uniform signs divided by $\sqrt N$ and the common scales from §2. Both inputs have Euclidean lengths in $[1,5/4)$ and are exactly representable with $P$ fraction bits. For each fixed input pair use the absolute per-output RMS divided by $\alpha\beta$,
$$
 E_{X,Y}=\frac{1}{\alpha\beta}\sqrt{\frac1r\mathbb E_{\rm algorithm}
     \|\widehat S-S(X,Y)\|^2}.
$$
Fix a positive integer $D$, budgets $R\ge N$ and $3\le b\le P$ integral. Minimize the maximum of $E_{X,Y}$ over these test inputs, allowing any such representative and algorithm of at most $R$ products satisfying §2 and $\bar b_w\le b$. Denote the infimum by $E_*$. Then
$$
 \boxed{\quad
 \frac1{128}\frac{2^{-b}}D\sqrt{\frac{s}{rR}}
 \ \le E_*\le\
 \frac1{\sqrt2}\frac{2^{-b}}D\sqrt{\frac{s}{rR}}.
 \quad} \tag{6}
$$
For the lower bound apply (5) with $\kappa_X=\kappa_Y=1/N$ and use (4). For the upper bound select the corrected frame divided by $D$. Compute each coordinate product $\lfloor R/N\rfloor$ times with independent rounding at precision $b$, and average in the exact decoder. Each unscaled product has magnitude $1/N$ and normalized variance at most $2^{-2b}/(4N^2)$. The sum of the squared decoder norms before replication is $Ns/D^2$. Finally use $\lfloor R/N\rfloor\ge R/(2N)$. This upper bound spends no precision budget on the decoder, and repetition requires fresh rounding, even for identical operands.

At $R=N$ the same conclusion holds with the **ordinary mean** of $b_t$ in the budget. The input marginal of length $N$ forces $\mu$ in (3) to be uniform. Equivalently, the row-volume bound of the orbit note gives $\prod_t g_t\ge(\sqrt{s}/D)^N$ by factoring the full-rank flattening and applying Hadamard twice, then use AM–GM on $\Phi_b$.

For $m_j=6$, $R=N$, $D=1$, and a fixed absolute tolerance, the required mean precision is $\tfrac{k}{2}\log_2(37/8)+O(1)$ as long as available precision $P$ can grow. This arithmetic contribution disappears on dividing by the canonical output's own RMS scale $\sqrt{s/(rN)}$. The orbit theorem quantifies absolute precision and dynamic range. It gives no extra relative penalty from $m$ on the canonical frame.

## Prior work and checks

The [earlier note](../Rank-and-growth-in-matrix-multiplication-December-12-2026/paper.pdf) supplies the common-precision three-scale argument and a stronger constant for exact encoders. [Dai and Lim](https://arxiv.org/abs/2207.08769) study the growth factor $\Gamma$. [Xie et al.](https://arxiv.org/abs/2609.26077) use a sum of squares of coefficient products in an FP8 operand-noise model and establish sharp results for real seven-product schemes. See [Croci et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC8905452/) and [El Arar et al.](https://arxiv.org/abs/2207.10321) on stochastic rounding and variance. The present argument concerns the specified product-rounding model with an encoder accuracy assumption. It gives no round-to-nearest lower bound, FP8 hardware prediction or unrestricted circuit lower bound. No claim of priority is made.

Run `python3 checks/precision_followup.py` for exact rational checks of mixed differences, endpoint variance, noisy encoders, and the frame example. The asymptotic and orbit results rely on the proofs above.
