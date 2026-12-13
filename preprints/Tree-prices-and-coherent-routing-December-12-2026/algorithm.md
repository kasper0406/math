# A certified parallel iteration for open chains

This supplement to [Tree prices and coherent routing](README.md) concerns computing the complex price. All logarithms are natural. We give an iteration with a sharp worst-case contraction factor depending only on the number of sites, and a certificate that avoids computing any matrix square root. We also give a bit-complexity argument for a rounded version. The [example code](checks/balance.py) uses fast floating-point proposals and an exact rational verifier. It does not implement the worst-case precision schedule.

## Setting and claims

Let $m\ge 2$ and let $C_j^s$ be matrices of size $r_{j-1}\times r_j$ over the complex numbers, $r_0=r_m=1$. The physical index $s$ ranges over a finite set at each vertex. The tensor has entries $C_1^{s_1}\cdots C_m^{s_m}$. Assume nonzero input and minimal internal dimensions, meaning $r_j$ is the rank of the flattening after site $j$. Put

$$
 N=\min_{G_0=G_m=1}\prod_{j=1}^m
 \left(\sum_s\|G_{j-1}^{-1} C_j^s G_j\|_F^2\right)^{1/2},
$$

where the internal $G_i$ are invertible. This is the tree formula with Hilbert–Schmidt costs. In the tree problem with gaps $a_e$ and parameter $\lambda$, whenever $k_e=2a_e/\lambda$ are positive integers, replace the matrix at each nonroot vertex by a product of $k_e$ Hilbert–Schmidt factors on its incoming edge. Insert scalar physical spaces. Schatten Hölder and splitting each singular value into $k_e$ equal powers give equality of the infima. For a path rooted at an endpoint this gives $m=1+\sum k_e$. In particular the four-site unit path at $\lambda=1/2$ gives $m=13$ and $P=\tfrac12\log N$.

We prove the following properties.

* The simultaneous updates below contract by $\cos(\pi/m)$ in a weighted maximum of Thompson distances. This rate is attained even by scalar chains.
* Exact rational local inequalities certify an interval for $\log N$ of width at most $\epsilon m(m^2-1)/6$. Here $\epsilon$ is the bound on each update residual, in log units.
* For Gaussian-rational matrices, one can enclose $\log N$ to error at most $2^{-t}$ in time polynomial in the explicitly supplied chain's input length and $t$. This result counts the expanded length $m$. It gives no polynomial dependence on the binary encoding length of exponentially large subdivision counts.

## Matrix update and convergence

For Hermitian positive definite $H_j=G_jG_j^*$ set $H_0=H_m=1$ and define

$$
 \Phi_j(Z)=\sum_s C_j^s Z C_j^{s*},\quad
 f_j=\operatorname{tr}\big(H_{j-1}^{-1}\Phi_j(H_j)\big),\quad
 A_i=\Phi_i^*(H_{i-1}^{-1}),\quad B_i=\Phi_{i+1}(H_{i+1}).
$$

The adjoint uses the trace pairing. Minimality implies that the vertically stacked matrices of site $i$ have full column rank and the horizontally concatenated matrices of site $i+1$ have full row rank. Otherwise the physical cut rank would drop. Thus $A_i,B_i$ are positive definite. The infimum of $\prod_j f_j$ equals $N^2$. Scaling the internal $H_i$ by positive scalars can equalize all $f_j$ at their geometric mean, by fixing them successively from the left. The product is unchanged. Hence the minimum of $\sum f_j$ equals $m N^{2/m}$. It is attained by compactness after bond compression and normalization as in the main proof.

Holding the neighbors fixed, the terms involving $H_i$ are $\operatorname{tr}(A_i H_i+B_i H_i^{-1})$. At any minimum the derivative in every Hermitian direction vanishes, giving $H_i A_i H_i=B_i$. The unique positive solution gives our simultaneous iteration, with every right hand side evaluated at the old iterate,

$$
 F_i(H)= A_i^{-1}\# B_i
 =A_i^{-1/2}(A_i^{1/2} B_i A_i^{1/2})^{1/2} A_i^{-1/2}.
$$

The positive geometric mean is increasing in both arguments. Indeed the square root is operator monotone, by integrating $x/(x+s^2)$ on $s>0$ with multiplier $2/\pi$. The Riccati equation also gives symmetry by inversion. Two positive factors scaled by $u,v$ scale their mean by $\sqrt{uv}$.

Use Thompson distance $d(X,Y)=\min\{s\ge0:e^{-s}Y\preceq X\preceq e^sY\}$. Inversion is an isometry and positive linear maps preserving definiteness are nonexpansive by the order definition. Consequently, writing $d_i=d(H_i,K_i)$ and $d_0=d_m=0$, we have

$$
 d(F_i(H),F_i(K))\le (d_{i-1}+d_{i+1})/2. \tag{1}
$$

Divide by $\sin(i\pi/m)$ and take the maximum on the interior. The addition formula gives the claimed factor. It is sharp since in a scalar chain with all cores equal to one, log metrics update by ordinary neighbor averaging, with the sine profile an eigenvector. The existing minimizing fixed point $H^*$ is unique and the iteration converges to it from every positive definite start. The rate bounds the decay of the initial distance. That initial distance can depend on the input.

## A certificate without square roots

For rational candidates choose a rational $q>1$. Check

$$
 q^{-1}H_i A_i H_i\preceq B_i\preceq qH_i A_i H_i\quad(1\le i<m). \tag{2}
$$

Check positive definiteness of $H_i$ as well. The mean is monotone, so $d(H_i,F_i(H))\le \tfrac12\log q\le(q-1)/2=:\epsilon$. By (1) the distances $d_i=d(H_i,H_i^*)$ satisfy $d_i\le\epsilon+(d_{i-1}+d_{i+1})/2$. Subtract $\epsilon i(m-i)$ and apply the discrete maximum principle to get $d_i\le\epsilon i(m-i)$. Each $\log f_j$ differs from its optimum value by at most $d_{j-1}+d_j$, using order and positivity of the trace pairing. It follows that

$$
 \boxed{\quad L-\epsilon\,m(m^2-1)/6\le\log N\le L,\qquad
 L=\tfrac12\sum_j\log f_j.\quad} \tag{3}
$$

Here the upper endpoint follows directly from feasibility. The [Lean proof](../../lean/PathBalance.lean) checks the scalar residual estimate and inexact update inequality. The matrix steps remain paper proofs.

## Bit complexity

We include details because exact matrix square roots and a unit-cost real-arithmetic model alone would not give the stated result. Use binary encodings. The following bounds permit deliberately loose polynomial precision.

**Input reduction.** For dense tensors take independent columns of the successive prefix flattenings as bases and express each next basis in the preceding one tensored with a physical space. This uses polynomially many rational operations with polynomial bit bounds by minors. For an explicitly supplied chain, minimality can be tested without forming the dense tensor. Successive left and right contractions of the double chain compute the two Gram matrices per bond. Their nonsingularity is equivalent to minimality. Clearing denominators once per site bounds the bit lengths of the entries by sums of local bit lengths and logarithms of path counts. The theorem for chain inputs assumes minimality. Scalar identity subdivisions of a minimal chain stay minimal.

**Bounded iterates.** Compute an integer $b\ge1$ such that all $A_i(I),B_i(I)$ lie between $2^{-b}I$ and $2^b I$. This requires only polynomially many bits and polynomial time, for instance by row bounds for these rational matrices and their inverses. The integer $b$ itself is polynomial in the input length by the determinant bounds. Thus $d(I,F_i(I))\le b$ and $d(I,H_i^*)\le b w_i$ for $w_i=i(m-i)$. Allow a per-step error at most $\eta\le1$ in each coordinate of Thompson distance. When $d_i\le D w_i$, (1) implies

$$
 d'_i\le D(w_i-1)+\eta
 \le\big((1-4/m^2)D+\eta\big)w_i .
$$

Starting at identity gives $D_s\le b(1-4/m^2)^s+m^2\eta/4$. Thus every iterate lies within $M=2(b+m^2)m^2$ of identity, uniformly in the step count. The matrices $A_i,B_i$ stay within $M+b$ of identity by order, and the same holds for the exact proposed means.

For example take $\eta=2^{-t-8}/m^5$ and perform enough steps that $b(1-4/m^2)^s\le m^2\eta/4$. For $m=2$ one step suffices. Otherwise $O(m^2(t+\log b+\log m))$ steps suffice. The sum of bond distances is then at most $m^5\eta/12$. The upper endpoint $L$ is within this amount of $\log N$. One can also output a certificate of form (2). In fact if all $d_i\le D$, monotonicity gives $e^{-D} A_i^*\preceq A_i\preceq e^D A_i^*$ and similarly for $B_i$, where stars here denote optimal values. To avoid any assumption that noncommuting congruences preserve a relative error for products, one may instead compute the endpoint error directly from the iteration bound. The following refinement ensures (2) if desired.

Choose an integer $J=O(M+b+1)$ with all $H_i,A_i,B_i$ and their optima between $2^{-J}I$ and $2^J I$. Thompson distance $D\le1$ gives operator-norm differences at most $2^{J+1}D$ for each of the three. Expanding one factor at a time gives $\|H_i A_i H_i-B_i\|\le 2^{3J+3}D$. Thus $D\le (q-1)2^{-4J-4}$ for $1<q\le2$ ensures (2) by comparison to $B_i$. Achieve this by decreasing $\eta$ and the transient bound by a further polynomial number of bits. For example $q=1+2^{-t-3}/m^3$ suffices for the desired accuracy.

**Computing one update.** For positive $A,B$ in these bounds the exact update equals $A^{-1}(AB)^{1/2}$ by similarity to the Hermitian matrix $A^{1/2}BA^{1/2}$. Its spectrum before the square root is in $[2^{-2J},2^{2J}]$. It suffices to approximate $\sqrt{x}$ there by a rational function with uniform relative error at most $\eta/8$. Indeed if $r$ is that function, $A^{-1}r(AB)=A^{-1/2} r(A^{1/2}BA^{1/2})A^{-1/2}$ obeys the corresponding order bounds. This identity allows exact evaluation using only rational matrix operations.

Use $\sqrt{x}=(2/\pi)\int_0^\infty x/(x+s^2)\,ds$. Truncate to $[2^{-K},2^K]$. Relative discarded mass is at most $2^{J+1-K}$, so choose $K=J+\lceil\log_2(256/\eta)\rceil$. On each interval $s=2^k u$, $1\le u\le2$, expand

$$
 \frac{x}{x+4^k u^2}=\frac{x}{x+(5/2)4^k}
 \sum_{l\ge0}\left(\frac{(5/2-u^2)4^k}{x+(5/2)4^k}\right)^l .
$$

The ratio has absolute value at most $3/5$, so $O(1+\log(1/\eta))$ terms give relative error below $\eta/128$ by the geometric remainder formula. The integrals of these polynomials in $u$ are rational. Approximate $2/\pi$ to relative error at most $\eta/128$ using the arctangent series in Machin's identity. This proves the claimed approximation with room to spare.

Evaluate using exact Gaussian-rational operations, then round the Hermitian result entrywise, preserving symmetry, to dyadics with operator error below $\eta 2^{-J}/8$ (a dimension times the maximum entry error suffices). Together these errors cost less than $\eta$ in Thompson distance. The rounding fixes a polynomial bound on the bits stored between steps. Within a step the inversions have polynomial bit bounds by minors, the powers have polynomial degree in a single rational matrix per interval, and sums over polynomially many terms have polynomial bit lengths by using products of common denominators. There is no iteration of exact rational inversions across unrounded steps. Finally enclose positive rational logarithms by range reduction to $[1,2]$ and the series for twice the inverse hyperbolic tangent of $(x-1)/(x+1)$, with rational geometric remainder. Reserve half the accuracy budget for these logarithms. This proves the claimed polynomial bit bound.

## Position relative to earlier methods

[Acuaviva et al., §3.3 and §5](https://arxiv.org/pdf/2209.14358) discuss gauge actions, open-boundary canonical forms and general canonical-form algorithms. Their half-chain comparison in §3.3 uses the contractions of the entire left and right halves. Here each update uses just the two adjacent transformed cores. [Bürgisser et al., Theorem 1.22](https://arxiv.org/pdf/1910.12375#page=19) give a more general high-accuracy algorithm with a weight-margin parameter. We make no claim that this representation has a small margin or that this is the first polynomial algorithm. The point of the path calculation is a sharp simultaneous-update rate independent of the bond dimensions and a directly checkable certificate. The use of the positive matrix geometric mean and Thompson distance is classical, compare [Lawson–Lim](https://doi.org/10.1137/050637637).
