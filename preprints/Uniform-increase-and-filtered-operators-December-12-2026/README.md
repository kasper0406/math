# Uniform increase and filtered operators

AI-assisted research note, 12 December 2026. Paper proofs for review. [Lean scope](../../lean/docs/003.md) · [Examples](checks/uniform.py) · [Exact two-site effects](effects.md)

A map can increase the price of a tensor by acting jointly on several sites. We allow arbitrarily large additional factors, called spectators, entangled with the input in any way. For the weighted singleton formula, a single use of the map suffices to prove a bound uniform in these factors. The same proof controls a whole instrument with a separate geometric charge for each outcome.

## Statement

Fix a finite set of sites and weights $a_i\ge0$. For a triangle take $a_A=(d_{AB}+d_{AC}-d_{BC})/2$ and cyclic permutations. Use natural logs, $\lambda>0$, and value $-\infty$ at zero. At each site group all factors, including spectators, **before** choosing bases. For nonzero $T$ define

$$
 H(T)=\inf_{B}\max_{q}\sum_i a_i h(q_i),\qquad
 P_v(T)=\inf_{B_v}\max_{q}\Big[\sum_i a_i h(q_i)+\delta_v h(q)+\lambda\mathbb E_q\log|T_e|_v\Big].
$$

Here $q$ is a law on the support in the indicated product basis, $q_i$ its marginals, and $h$ Shannon entropy. For $H$ use arbitrary complex bases. At infinity use orthonormal bases and $\delta_v=\lambda/2$. At finite places use integral isometries after arbitrary finite extensions and $\delta_v=0$. Absolute values extend the standard ones on the rationals. Work over a totally imaginary number field $K$ for global inputs and maps. The complex argument also works directly over $\mathbb C$.

For a nonzero map $L:\bigotimes_i V_i\to\bigotimes_i W_i$, regroup its coefficients into

$$
 C_L\in\bigotimes_i\operatorname{Hom}(V_i,W_i).
$$

A leg at a new destination can be handled by giving that site a one-dimensional acted input. Let $U_F(L)$ be the supremum of $F((L\otimes I)X)-F(X)$ over nonzero inputs and arbitrary finite spectator spaces $E_i$ with $X\in\bigotimes_i(V_i\otimes E_i)$. Use $K$ for $H$ and $K_v$ for $P_v$. The norm of $L$ is the operator norm for Euclidean or maximum coefficient norms.

**Theorem 1.** With these conventions,

$$
 U_H(L)=H(C_L),\qquad
 U_{P_v}(L)=P_v(C_L)\quad(v\nmid\infty),\qquad
 \boxed{U_{P_v}(L)\le U_H(L)+\lambda\log\|L\|_v}\quad(\text{all }v).
$$

**Theorem 2.** At infinity let $G(X)=\exp(2P_\infty(X)/\lambda)$. For any finite family of nonzero maps $L_b$ with common domain and possibly different output spaces,

$$
 \boxed{\displaystyle
 \sum_b e^{-2H(C_{L_b})/\lambda}G((L_b\otimes I)X)
 \le \left\|\sum_b L_b^*L_b\right\|_{\rm op}G(X).}
$$

This implies Theorem 1 at infinity. For product Kraus maps with $\sum_b L_b^*L_b\le I$ it gives strong monotonicity under separable instruments, on pure inputs with the individual outcomes retained, for **every** $\lambda>0$. Indeed each geometric charge is zero. For normalized input the summands are the outcome probabilities times $G$ on normalized outputs. This includes any number of parties.

**Scope.** More spectator sites may be added with any nonnegative weights of their own while retaining the original weights. The bounds are independent of these additional weights since a spectator-only site contributes a single identity factor to $C_L$. This covers arbitrary operations and spectators within a fixed triangle. The metric on a larger weighted star gives pair distances $a_i+a_j$. Arbitrary Euclidean placements need not have this form. We do not construct a consistent assignment on the entire plane.

## Geometric and finite-place proof

For positive weights use the following elementary observation. On any nonempty finite support $D$, take $p_i$ to be the marginals of a maximizing law in the entropy problem with real costs $c_e$. Every used coordinate has positive mass. Otherwise mixing in a missing entry with small mass $t$ gains at least one positive multiple of $-t\log t$ against losses of order $t$. Differentiation toward each point mass gives

$$
 c_e+\sum_i r_{i,e_i}\le M,\qquad
 r_{ij}=-a_i\log p_i(j),\qquad \sum_j e^{-r_{ij}/a_i}=1,
$$

where $M$ is the maximum. Conversely these inequalities imply the upper bound $M$ by Gibbs' inequality. Unused rows may be omitted or assigned infinite cost.

For $H$, a local linear map cannot increase the value. In increasing order of $r_{ij}$ choose a basis of the successive spans of the images of the basis vectors, keeping the cost of each independent vector. Extend by unused vectors if necessary. New support entries have total cost at most the old bound, and the sums of exponentials are at most one. For a finite-place contraction the same argument uses a reference isometric basis adapted to the nested image spans. Such bases exist by extending bases of successive saturated submodules of the reference lattice over a discrete valuation ring. Each new nonzero tensor coefficient is bounded in absolute value by the largest contributing old one. Apply the observation with $c_e=\lambda\log|T_e|_v$. Taking infima proves monotonicity. Product subadditivity in either case follows by using product bases, marginal entropy subadditivity and, at finite places, a common extension.

Contract $C_L\otimes X$ by local evaluation at each site. These evaluations have maximum-norm operator norm one, including with spectators. Thus the respective gains are at most $H(C_L)$ and $P_v(C_L)$. Equality follows by taking the input $\bigotimes_i\sum_j e_j\otimes e_j^*$ with the dual copies retained locally. This product of local vectors has price zero in both cases and gives $C_L$ on output. The same two arguments apply at arbitrary placements for any geometry with product subadditivity, the corresponding local monotonicity and these local normalizations.

Finally $P_v(C_L)\le H(C_L)+\lambda\log\|L\|_v$ at finite places. A minimizing complex support exists because there are only finitely many supports. Its equations and nonvanishing conditions have a solution over $\overline K$ by polynomial solvability, hence over a finite extension at $v$. Adapt isometric bases to its increasing cost flags as above. All new entries have total geometric cost at most $H(C_L)$ and magnitude at most the maximum original coordinate of $L$, which equals its operator norm. This proof does not require the difficult product lower bound.

## A single-use proof at infinity

Use the auxiliary norm expression

$$
 P_\infty(X)=\inf_{e,x}\left[\lambda\log\|D_x X\|_2+B(x)\right],\qquad
 B(x)=\sum_i a_i\log\sum_j e^{-\lambda x_{ij}/a_i}.
$$

In orthonormal product bases $e$, $D_x$ multiplies the coefficient with indices $j$ by $\exp(\sum_i x_{i,j_i})$. For fixed bases, write the squared norm as a sum and use the log-sum-exp variational formula. Minimax exchanges the compact probability simplex and the real log lengths since the objective is continuous, concave in the law and convex in the lengths. Minimizing each leg penalty plus its linear term gives $a_i h(q_i)$, with boundary values by limits. This proves the expression.

Fix input bases $e_{ij}$ of the **grouped** spaces $V_i\otimes E_i$ and lengths $x_{ij}$. For branch $b$ choose arbitrary local operator bases $A_{ik}$ realizing $H_b=H(C_{L_b})$, suppressing $b$ in their indices. Apply the observation with zero costs. For each site list the vectors

$$
 (A_{ik}\otimes I_{E_i})e_{ij}
 \quad\text{at log length}\quad x_{ij}+r_{ik}/\lambda .
$$

Read the list in increasing order and orthonormalize, skipping dependent vectors. Assign the retained log lengths $y_{b,i\ell}$ to the resulting output basis. Any orthogonal complement is unused and can be given lengths tending to infinity. The output penalty in this limit satisfies $B(y_b)\le B(x)$ because before skipping vectors the sum of exponentials on leg $i$ is exactly

$$
 \sum_{j,k}e^{-\lambda x_{ij}/a_i}p_i(k)=\sum_j e^{-\lambda x_{ij}/a_i}.
$$

Each input basis vector of total log length $s$ maps into the span of output basis vectors of total log length at most $s+H_b/\lambda$. Indeed each supported tuple of operators obeys the bound on the sum of $r_{ik}$, and orthonormalization only moves terms earlier.

**Weighted matrix lemma.** Suppose a matrix $M$ has squared operator norm at most $C$ and nonnegative input and output weights $u_j,v_k$. If $M_{kj}=0$ whenever $u_j<v_k$, then

$$
 \sum_k v_k|(Mz)_k|^2\le C\sum_j u_j|z_j|^2.
$$

At each threshold $t>0$, output rows with $v_k\ge t$ depend only on columns with $u_j\ge t$. Apply the operator bound to that truncated input, then integrate over $t$. The [Lean proof](../../lean/WeightedFiltration.lean) uses a finite sum over the distinct levels.

Stack all maps $L_b\otimes I$ vertically, with their own orthonormal output bases. The squared bound is $C=\|\sum_b L_b^*L_b\|_{\rm op}$, unchanged by spectators. Use weights $e^{2s}$ on input and $e^{2(s'-H_b/\lambda)}$ on an output of log length $s'$ in branch $b$. The lemma gives

$$
 \sum_b e^{-2H_b/\lambda}\|D_{y_b}(L_b\otimes I)X\|_2^2
 \le C\|D_x X\|_2^2.
$$

Multiply by $e^{2B(x)/\lambda}$, use the output penalty inequalities and take the input infimum. This proves Theorem 2. All assertions extend to zero weights by continuity for each fixed input, since changing weights changes the price by at most $\sum_i |\Delta a_i|\log\dim V_i^{\rm grouped}$. Pass to the supremum only afterwards.

## Sharpness and interpretation

On two sites at distance $w$, controlled addition modulo $d$ sends $d^{-1/2}\sum_j |j,0\rangle$ to a normalized wire. Its operator norm is one and its coefficient tensor has matrix rank $d$. The increase is exactly $w\log d$. In contrast the [two-site effect calculation](effects.md) gives an operation with zero archimedean gain and strictly positive geometric gain.

The [adelic comparison theorem, item 4](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L419) already gives a uniform increase bound for its system on the full plane. Its [envelope argument](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1502-L1561) uses short decompositions of powers. Here the local formula is specified in advance. The argument above uses no regularization and keeps branch-dependent costs. For the global and complex optimizations see [Christandl–Vrana–Zuiddam](https://arxiv.org/abs/1709.07851), [Vrana](https://arxiv.org/abs/2008.11108) and [Bugár–Vrana](https://arxiv.org/abs/2309.11429). Compare [Gheorghiu–Gour](https://arxiv.org/abs/1205.2667) for separable operations. No priority claim is made.

Run `uv run checks/uniform.py` from this directory. The checks exercise specific matrices and the construction of the flags. Mathematical claims rest on the proofs above.
