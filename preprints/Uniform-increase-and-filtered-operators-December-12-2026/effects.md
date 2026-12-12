# Exact gains for shared-label effects

This is a supplement to [Uniform increase and filtered operators](README.md). An effect here is a scalar-valued linear map. We allow all the spectators in that note, including extra weighted sites. This calculation concerns the archimedean formula.

## Result

Let $k\ge2$ and let $L$ be contraction against $\sum_{j=1}^d c_j |j\ldots j\rangle$ on the acted sites, in orthonormal local systems. Absorb phases into one basis and omit zeros, so $c_j>0$. Put

$$
 x_i=2a_i/\lambda,\quad u=\sum_{i=1}^k x_i,\quad
 M=\max\left\{1-u,\ \sum_{i=1}^k(x_i-1)_+,\ u-k+1\right\}.
$$

Then the exact uniform gain is

$$
 \boxed{\displaystyle U_{P_\infty}(L)=\lambda\log\|c\|_{2/M}.}
$$

Use the maximum at $M=0$, and the ordinary power expression even for exponents below one. Only the acted sites occur in $M$. The middle term can be essential. At $x=(2,1/4,1/4)$ the three candidates are $-3/2,1,1/2$.

For **any bipartite effect**, singular value decomposition gives this form. If $w=a_1+a_2$ then $M=|1-2w/\lambda|$ and $1/r=|1/2-w/\lambda|$ for the singular-value exponent $r$. In particular the unnormalized trace cap $\sum_j\langle j,j|$ has gain $|w-\lambda/2|\log d$.

**A failed adelic strengthening.** For that cap over $\mathbb Q(i)$ on two sites or on a triangle, the geometric gain is $w\log d$, as is every finite-place gain by Theorem 1 and the unit Smith entries. At $\lambda=2w$ its archimedean gain is zero. With $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$ this gives
$\sum_v n_v(U_{P_v}(L)-U_H(L))=-w\log d<0$ for $d\ge2$. The smallest instance here uses $d=2$. This refutes a proposed lower bound for operation gains. The comparison for tensor values is unaffected.

## Upper bound

Write $N(X)=e^{P_\infty(X)/\lambda}$. Normalizing the auxiliary lengths in the [main proof](README.md) gives

$$
 N(X)=\inf_{R_i}\left\|\left(\bigotimes_i R_i^{-x_i/2}\right)X\right\|_2 ,
$$

where each $R_i$ is a positive definite density matrix of trace one on the grouped leg. Indeed normalize $e^{-\lambda\ell_j/a_i}$ to a probability vector for the log lengths $\ell_j$. Extra spectator-only filters commute with the effect. We hold them fixed in the argument. Initially use positive weights, then pass to zero weights by continuity for each fixed input.

Scale $c$ to have $\|c\|_{2/M}=1$. If $M>0$ put $r_j=c_j^{2/M}$, a probability vector. For $M=0$ take any strictly positive probability vector and retain the extra factors $c_j\le1$ throughout. Let $S=\{i:x_i>1\}$, $E=\sum_i(x_i-1)_+$, $y_i=\min(x_i,1)$, $v=\sum_i y_i$. Then

$$
 M=E+B,\qquad B=\max(1-v,0,v-k+1).
$$

For each input density $R_i$ on the acted factor times its spectator, write $J_{ij}=\langle j|\otimes I$. We construct output densities $Q_i$ on the spectator. For $i\notin S$ take the partial trace of $R_i$ over the acted factor. For $i\in S$ put

$$
 T_i=\sum_j r_j^{x_i-1}J_{ij}R_i^{x_i}J_{ij}^*,\qquad
 Z_i=\operatorname{tr} T_i^{1/x_i},\qquad Q_i=T_i^{1/x_i}/Z_i .
$$

All are positive definite. We have $Z_i\le1$. Expand $R_i$ spectrally. For a unit eigenvector with eigenvalue $t$, form the matrix $V$ of its spectator columns on the selected labels, so $\|V\|_2\le1$ in Schatten notation. The contribution to $T_i$ is $t^{x_i} V D^2 V^*$ with $D=\operatorname{diag}(r_j^{(x_i-1)/2})$. Its $1/x_i$ power has trace

$$
 t\|VD\|_{2/x_i}^{2/x_i}
 \le t\left(\|V\|_2\|D\|_{2/(x_i-1)}\right)^{2/x_i}\le t.
$$

Schatten Hölder here follows also for small exponents by log-majorization of singular values from exterior powers followed by scalar Hölder. Sum by trace subadditivity for positive matrices to a power in $(0,1)$, for example [Bourin–Hiai, Theorem 2.1](https://arxiv.org/pdf/1012.5171#page=2).

For $i\in S$ freeze the operators
$A_{ij}=r_j^{(x_i-1)/2} Q_i^{-x_i/2}J_{ij} R_i^{x_i/2}$.
They obey $\sum_j A_{ij}A_{ij}^*=Z_i^{x_i} I\le I$.
For other sites put $A_{ij}(z)=Q_i^{-z/2} J_{ij} R_i^{z/2}$. At $z=1$ the same row bound holds by partial trace, and at $z=0$ these are $J_{ij}$.

Interpolate the operator

$$
 K(z,b)=\sum_j r_j^{b/2}\bigotimes_i A_{ij}(z_i),
$$

with the frozen factors understood. Include the extra $c_j$ when $M=0$. Consider subsets $D$ containing $S$. At a vertex take $z_i=1_{i\in D}$ on the unfrozen sites, with $b=1$ if $D$ is empty or full and zero otherwise.

* If $D$ is nonempty and proper, one untouched site forces cross terms in $KK^*$ to vanish. The diagonal sum is at most the tensor product of the row sums on $D$ times identities elsewhere, hence at most $I$.
* For full $D$, Cauchy–Schwarz with $\sum_j r_j=1$ bounds $KK^*$ by the diagonal sum, again at most $I$. For empty $D$ the acted coordinate rows are orthogonal and $KK^*\le I$ directly.

The bounds persist for arbitrary imaginary parts. Imaginary density powers give common unitaries on the left and right, and imaginary label powers give harmless phases. The three-lines theorem along real segments therefore bounds the norm by one throughout the convex hull of these vertices, iterating the segment argument. All strip functions are bounded in finite dimension.

The target $(z_i=x_i\text{ off }S,b=B)$ belongs to this hull. For $v\le1$ use the empty set and singletons with inclusion probabilities $y_i$. For $v\ge k-1$ use the full set and complements of singletons. Otherwise the cube clipped by $1\le\sum y_i\le k-1$ has only nonempty proper binary vertices, since two fractional coordinates can be perturbed oppositely and one fractional coordinate cannot lie on an integer sum boundary. Coordinates equal to one force inclusion in every vertex of positive mass. These choices give the required total mass $B$ on empty and full sets.

At the target the combined label weights are $r_j^{(B+E)/2}=c_j$ when $M>0$. Thus the operator just bounded is exactly

$$
 \left(\bigotimes_i Q_i^{-x_i/2}\right)(L\otimes I)
 \left(\bigotimes_i R_i^{x_i/2}\right).
$$

Apply it to the filtered input and take the infimum. This proves $N((L\otimes I)X)\le N(X)$ at the chosen normalization.

## Attainment

We use the diagonal formula on any set $D$ of at least two sites. A shared label with coefficients $r_j^{(1+\sum_{i\in D}x_i)/2}$ has $N=1$. Here is a justification. Work on the used subspaces, since isometric inclusion and projection preserve the value by Theorem 1. In the auxiliary expression use invertible filters $g_i$ in place of diagonal lengths by polar decomposition. The log objective for $N$ is

$$
 \log\|(\bigotimes_i g_i)X\|_2 + \sum_i\log\|g_i^{-1}\|_{2/x_i}.
$$

It is convex along $g_i(t)=e^{tH_i}g_i$ for Hermitian $H_i$. The first term is log-sum-exp up to scaling. The sum of the largest $m$ log singular values of $g_i^{-1}e^{-tH_i}$ is convex by applying three lines to its $m$th exterior power, with equality in the interpolation for the full determinant. Majorization and convexity of log-sum-exp give convexity of each penalty. Every endpoint is accessible up to left unitaries by polar decomposition. At $g_i=\operatorname{diag}(r_j^{-x_i/2})$ the filtered state has entries $\sqrt{r_j}$ and reduced density $\operatorname{diag}(r)$ on each site. Differentiating the first term gives $\sum_i\operatorname{tr}(H_i\operatorname{diag}(r))$. Differentiating the inverse penalties gives its negative. This stationary point has objective zero and is globally minimizing. A normalized local vector on one site has $N=1$ directly. Such product factors can be inserted or deleted by local norm-one maps.

If $M=0$, select a maximizing basis label. For $M>0$ the following inputs all have $N=1$.

* If $M=1-u$, use the shared label with coefficients $r_j^{(1+u)/2}$. The scalar output is $\sum_j r_j=1$.
* If $M=u-k+1$, use at each site a local vector $\sum_j\sqrt{r_j}|j,j\rangle$ with the second index retained. Output coefficients are $r_j^{(M+k)/2}=r_j^{(1+u)/2}$.
* In the remaining case $M=E$ and $R=\{1,\ldots,k\}\setminus S$ has at least two sites. Use the same local vectors on $S$. On $R$ use one shared label with local words $|j,j\rangle$ and coefficients $r_j^{(1+\sum_{i\in R}x_i)/2}$. The output is again the full shared label with coefficients $r_j^{(1+u)/2}$ since $E+|S|=\sum_{i\in S}x_i$.

All witnesses are finite and use at most one $d$-dimensional spectator per acted site. For zero weights the diagonal formula and upper estimates pass to the limit for each input. Restoring the original scale gives the claimed equality.
