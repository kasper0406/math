# How fast must the error vanish to preserve a tree price?

Supplement to [Tree prices and coherent routing](paper.pdf), 13 December 2026. All spaces are finite-dimensional and complex. All logarithms are natural. We determine a pure-state smoothing curve on a tree with one central edge and any number of leaves attached to its two ends. Only the attached vertices count as leaves, even when a center has degree one. This includes a four-party path with arbitrary positive lengths. We allow unrestricted approximating vectors on the same spaces, including ones without permutation symmetry.

## Result

Let $X$ be a unit vector. Use the paper's price $P_\lambda$ with the parameter now explicit. Fix $T=2/\lambda>0$ and $r>0$. Put
$$
 S_n(r)=\inf\{P_{2/T}(Z):\ \|Z\|_2=1,\quad
 |\langle Z,X^{\otimes n}\rangle|^2\ge 1-e^{-nr}\}.
$$
Copies are grouped by site. Define $\Lambda(t)=t P_{2/t}(X)$ for $t>0$, with $\Lambda(0)=0$.

**Theorem.** For the trees just specified,
$$
 \boxed{\displaystyle
 S_n(r)=n F_T(r)+O_{X,T,r,\mathrm{tree}}(\sqrt{n\log(n+1)}),\qquad
 F_T(r)=\min_{0<t\le T}\left\{\frac{\Lambda(t)+r}{t}-\frac rT\right\}.}
$$
The upper error alone is $O(\log(n+1))$. The pressure $\Lambda$ is convex and differentiable on the positive half-line. In any minimal minimizing realization at parameter $2/T$, let $\pi_e$ be the eigenvalue list of the child's normalized input density. The exact threshold is
$$
 r_* = T\left(\sum_e a_e h(\pi_e)-P_{2/T}(X)\right)\ge0 .
$$
For $r\ge r_*$ the limit $F_T(r)$ equals $P_{2/T}(X)$. For $0<r<r_*$ it is strictly smaller. For $r>r_*$ both errors can be taken $O(\log(n+1))$.

Section 5 gives the corresponding operational cost for the coherent supply model. General LOCC conversion rates between arbitrary states are outside this result.

## 1. Scalar reduction

For each joint Schur sector of the exact target write $p_\mu=\|X_\mu\|_2^2$, $J_\mu=-(\log p_\mu)/n$, $h_\mu=\sum_e a_e h(\mu_e/n)$, omitting zero sectors. Keep $d_e,D,L$ from Theorem 1 of the paper. Uniformly on compact subintervals of $t>0$,
$$
 0\le \Lambda(t)-\max_\mu(t h_\mu-J_\mu)\le C\log(n+1)/n. \tag{1}
$$
Hence $\Lambda$ is convex. The slopes of the lines are in $[0,\sum_e a_e\log d_e]$, and $0\le\Lambda(t)\le t\sum_e a_e\log d_e$ by the norm and rank bounds. For any fixed minimal realization with positive singular values $s_{ei}$ on the edge maps, the function
$$
 2\log\|R\|_2+\sum_e t a_e\log\sum_i s_{ei}^{2/(t a_e)}
$$
is a smooth upper bound on $\Lambda$, touching it wherever that realization minimizes. At each positive $t$ a minimizer exists. Convexity forces the left and right derivatives to agree with the touching derivative, namely $\sum_e a_e h(\pi_e)$ with $\pi_{ei}\propto s_{ei}^{2/(t a_e)}$. In particular the derivative is continuous. The function $J(t)=t\Lambda'(t)-\Lambda(t)$ is continuous and nondecreasing by convexity, nonnegative, and tends to zero at zero.

The displayed minimum in the theorem exists since $r>0$. Its objective has derivative $(J(t)-r)/t^2$. Thus the minimum is at $T$ if $J(T)\le r$ and is strictly below the endpoint value otherwise. This also handles constant intervals of $J$.

Put $b_n=\sqrt{\log(n+1)/n}$. Any maximizing sector of (1) satisfies, uniformly on such compact intervals,
$$
 |h_\mu-\Lambda'(t)|+|J_\mu-J(t)|=O(b_n). \tag{2}
$$
Indeed, in the sector norm bound of the paper, keep the exact relative entropy term in Gibbs' inequality. For an optimal realization this gives
$$
 t h_\mu-J_\mu\le\Lambda(t)-t\sum_e a_e D_{\rm KL}(\mu_e/n\Vert \pi_e).
$$
Pad with zeros as needed. Nonzero sectors fit the bond ranks. The sum of divergences is $O(b_n^2)$ by (1). Entropy in fixed dimension is Lipschitz in the square-root coordinates since $-z^2\log z^2$ has bounded derivative on $[0,1]$. Also $\|\sqrt u-\sqrt v\|_2^2\le D_{\rm KL}(u\Vert v)$ by $-\log x\ge1-x$ applied to $\sqrt{v_i/u_i}$ on the support of $u$. This proves the entropy estimate and (1) gives the other one.

**Upper bound.** Discard all sectors with $p_\mu<e^{-nr}/(n+1)^L$ and normalize the retained sum. This loses at most $e^{-nr}$ in squared fidelity. The rank and ordinary sum estimates of the paper give the upper bound $n\max_{\rm retained}(h_\mu-J_\mu/T)+O(\log(n+1))$ on its price, including normalization. For $0<t\le T$ each retained score satisfies
$$
 h_\mu-J_\mu/T\le \Lambda(t)/t+(1/t-1/T)(r+L b_n^2).
$$
Choose a minimizer for $F_T(r)$.

## 2. Two-sided compression

The lower bound must apply to arbitrary approximants. Projecting such a vector on a joint sector can itself be nonlocal. Instead we project only at the leaves and estimate the middle matrix by the following lemma.

**Lemma.** Let $M$ be a matrix, $\tau>0$, and $U,V$ the isometries of its matched left and right singular vectors with singular values at least $\tau$, including every tie. Let their column count be $k>0$. For orthogonal projections $Q,R$ assume
$$
 \operatorname{tr} U^*(I-Q)U,\quad \operatorname{tr} V^*(I-R)V\ \le\ k/1000 .
$$
Then $QMR$ has at least $0.8k$ singular values at least $0.8\tau$.

**Proof.** Write $M=U\Sigma V^*+E$, where $EV=0$ and $\|E\|_{\rm op}\le\tau$. The spectral subspaces of $U^*QU$ and $V^*RV$ for $[0.99,1]$ each have codimension at most $0.1k$. Restrict $x$ to the second good space and require $y=\Sigma V^*RVx$ to lie in the first. These linear conditions leave dimension at least $0.8k$. Then $\|y\|\ge0.99\tau\|x\|$ and $\|(I-R)Vx\|\le0.1\|x\|$. Thus
$$
 \|QMRVx\|\ge\sqrt{0.99}\|y\|-\|E(R-I)Vx\|>0.8\tau\|x\|
$$
for nonzero $x$. Apply min–max. Including the whole high singular subspace ensures that arbitrarily large singular values never enter the error estimate.

**Why the cutoff matters.** For $M=\operatorname{diag}(10^6,1)$ take $Q,R$ to project onto the lines spanned by $(1,1000)$ and $(-1,1000)$. Both retain more than $0.999$ of the squared norm of the second coordinate, yet $QMR=0$. Controlling only one selected singular block would give a false lemma.

## 3. Paying for all cuts at once

Fix a nonzero sector $\mu$. Call the central edge $m$, let $f_e$ be the dimension of the symmetric group representation of shape $\mu_e$, and put $B=\binom{d_m}{2}$. We claim that whenever a vector $Z$ satisfies
$$
 \|Z-X^{\otimes n}\|_2^2\le p_\mu/[100(n+1)^B],
$$
then
$$
 P_{2/T}(Z)\ge n(h_\mu-J_\mu/T)-O(\log(n+1)). \tag{3}
$$
The constants are independent of $\mu$ and $Z$.

Apply the local shape projections on every leaf to both vectors. Across the middle cut write the target matrix as $M$ and the approximant as $M'$, using the dual of the right space as domain. The Hilbert–Schmidt error cannot grow. The target is invariant under simultaneous permutations. The middle shape block of $M$ has squared norm $p_\mu$ and rank at most $(n+1)^B f_m$ by the smaller side Weyl bound. Its singular values occur with multiplicity at least $f_m$ by Schur's lemma. As $M$ intertwines the permutation actions, this is a genuine singular block. Thus at
$$
 \tau=\sqrt{p_\mu/((n+1)^B f_m)}
$$
the full high singular spaces have dimension $k\ge f_m$. Both spaces are invariant. The normalized projector onto either one has, on each leaf of that side, a reduced density commuting with the permutations and supported on its specified shape. This density has operator norm at most $1/f_e$ by Schur's lemma, also on the dual side.

Take an optimal realization of the projected approximant rooted at the left center, writing $\lambda=2/T$. Its cost is at most $N(Z)$ by local contractivity. For each leaf map $A_e$ trim its largest $\lfloor c f_e\rfloor$ left singular directions by a projection $Q_e$ onto their orthogonal complement. Here $c=1/[1000(1+\#\text{leaves})]$. If necessary include zero directions. Then
$$
 \|Q_e A_e\|_{\rm op}\le (c f_e)^{-a_e/\lambda}\|A_e\|_{\lambda/a_e}.
$$
Let $Q,R$ be the products on the two sides, taking the dual projections on the matrix domain. The discarded mass of either high space divided by $k$ is at most the sum of the leaf losses, at most $1/1000$. Apply the lemma. The squared Hilbert–Schmidt perturbation is at most $f_m\tau^2/100$. Hence $QM'R$ has at least $f_m/2$ singular values at least $0.4\tau$. Indeed the error has fewer than $0.1 f_m$ singular values above $0.4\tau$, so intersect the good input space with the complement of those error directions.

Before applying the leaf maps the middle matrix factors through the root matrix of Hilbert–Schmidt norm $\|R_{\rm root}\|_2$ and the central map of Schatten exponent $\lambda/a_m$. Put $1/p=1/2+a_m/\lambda$. Schatten Hölder and the leaf bounds give
$$
 0.4\tau (f_m/2)^{1/p}\le \|QM'R\|_p
 \le N(Z)\prod_{e\ne m}(c f_e)^{-a_e/\lambda}.
$$
This gives $N(Z)\ge c'\sqrt{p_\mu}(n+1)^{-B/2}\prod_e f_e^{a_e/\lambda}$ for a fixed positive $c'$. Finally $\log f_e=n h(\mu_e/n)+O(\log(n+1))$ uniformly. For fixed row bound $d$ the hook formula is $n!\prod_{i<j}(\mu_i-\mu_j+j-i)/\prod_i(\mu_i+d-i)!$. It differs from the row multinomial by at most polynomial factors in either direction. This proves (3).

## 4. Lower bound and threshold

Choose a compact interval $[t_0,T]$ with $0<t_0<T$ and $J(t_0)<r/2$. Choose $A$ greater by at least one than the uniform error constant in (2). For large $n$, if $J(T)\le r-A b_n$ take $t=T$. Otherwise choose $t$ in the interval with $J(t)=r-A b_n$. A maximizing sector at $t$ has $J_\mu\le r-b_n$. After a global phase choice every admissible approximation has squared error at most $2e^{-nr}$, which satisfies the hypothesis of (3) for large $n$ since $n b_n\gg\log(n+1)$. Now
$$
 h_\mu-J_\mu/T
 =\Lambda(t)/t+(1/t-1/T)J(t)+O(b_n)
 \ge F_T(r)-O(b_n).
$$
If $t=T$ the multiplier of $J(t)$ vanishes. In the other case the replacement by $r$ costs at most $A b_n/t_0$. This proves the theorem, including equality at the threshold. For $r>J(T)$ we eventually always use $T$ and (1) itself gives the logarithmic remainder in (3).

## 5. Operational cost at exponential accuracy

Use the [coherent Bell allocation model](preparation.md) with $\delta=1/T$. Supply a common coherent flag with probabilities $p_j$ and conditional edge pairs of ranks $r_{ej}$. Charge
$$
 \delta\log\sum_j p_j\exp\left((\sum_e a_e\log r_{ej}+W\ell_j)/\delta\right),
 \qquad W=\sum_e a_e,\qquad \sum_j e^{-\ell_j}\le1.
$$
Allow deterministic finite-round LOCC with no other shared resource and final density operator $\rho$ satisfying $\langle X^{\otimes n}|\rho|X^{\otimes n}\rangle\ge1-e^{-nr}$. Let $C_n(r)$ be the infimum of this cost, using either real lengths or binary prefix codes.

**Corollary.** For the same trees and parameters,
$$
 n F_T(r)-O(\sqrt{n\log(n+1)})\le C_n(r)\le n F_T(r)+O(\log(n+1)).
$$
The lower error improves to $O(\log(n+1))$ for $r>r_*$.

For the upper bound supply only the retained sectors of Section 1 with probabilities $p'_\mu=p_\mu/\sum_{\nu\text{ retained}}p_\nu$. The exact decoder in the preparation note works unchanged on this subset. The sum of log edge ranks weighted by lengths is at most $nh_\mu+D\log(n+1)$ for each label. Use a fixed-length binary code for at most $(n+1)^L$ labels. Bounding the exponential sum by its largest summand times the number of labels gives
$$
 C_n(r)\le n\max_{\mu\text{ retained}}(h_\mu-J_\mu/T)+O(\log(n+1)).
$$
This includes renormalization since $\sum_{\nu\text{ retained}}p_\nu\ge1-e^{-nr}$.

For the converse refine the protocol, including discarded local registers, into pure branches $Z_i$ with probabilities $w_i$. For general measurement alphabets use the finite product Kraus representation explained in the preparation note. The average infidelity is at most $e^{-nr}$. Branches with infidelity at most $2e^{-nr}$ have total probability at least $1/2$. The proof of Section 4 still applies to every such branch since $4e^{-nr}$ in place of $2e^{-nr}$ satisfies (3)'s error requirement for large $n$. Theorem 3 and the Kraft calculation in the preparation note give
$$
 C(\Omega,\ell)\ge P_{2/T}(\Omega)
 \ge T^{-1}\log\sum_i w_i e^{T P_{2/T}(Z_i)}.
$$
Keeping only the good branches costs at most $(\log 2)/T$. The uniform lower bound follows. This proof includes mixed outputs and does not condition the instrument inequality on success.

## Baselines and limitations

[Bugár, Theorem 3.10 and Corollary 4.7](https://arxiv.org/pdf/2509.22152) treats asymptotic equipartition and evaluates smoothing limits for singleton-weight measures. [Vrana, §3](https://arxiv.org/pdf/2008.11108) develops singleton Schur large deviations. [Bugár and Vrana, Example 4.10](https://arxiv.org/pdf/2208.14438) give the underlying observable. [Yamasaki, Soeda and Murao, Theorem 7](https://arxiv.org/pdf/1705.00006) give approximate tree preparation bounds with fixed Bell resources. Here the error decays exponentially at a prescribed rate and the central cut can separate two groups of parties. We use the paper's one-copy identity at every positive parameter. We do not assume a joint large-deviation principle. The argument does not handle a chain of several internal cuts.

For a normalized shared label with probabilities $p_i$, the direct-sum law gives $\Lambda(t)=(1+tW)\log\sum_i p_i^{1/(1+tW)}$. The threshold reduces to $D_{\rm KL}(q\Vert p)$ with $q_i\propto p_i^{1/(1+TW)}$ on the support. A flat law has zero threshold. The [small checks](checks/smoothing.py) illustrate this calculation and the compression issue. The [Lean proof](../../lean/Compression.lean) checks the linear subspace and norm argument of Section 2 given its good-space bounds. The spectral reductions, asymptotics and operational statement remain paper proofs. This is an AI-assisted result for review, with no claim of priority.
