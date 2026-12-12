# When does a finite-place price reach its limit?

This note concerns the [three-site formula](paper.pdf) at a finite place. Use natural logs and the normalized absolute value. Let $a_i\ge0$, call $i$ active if $a_i>0$, and put $W=\sum_i a_i>0$. For a nonzero tensor over a finite extension of $\mathbb Q_p$ set
$$
 R_T(\lambda)=P_v(T;\lambda)-\lambda\log F_v(T),\qquad
 A(q)=\sum_i a_i h(q_i).
$$
Scale to maximum coefficient one. Restrict each active leg to its flattening image with the induced norm, using an integral orthonormal basis. This preserves the local price by isometric inclusion and projection. Denote the resulting dimensions by $d_i$ and put $H_0=H_{\rm red}(T)$, the minimum over residue bases of the maximum of $A$ on the reduced support, over the algebraic closure of the residue field. The unit entries in every allowed basis give $R_T\ge H_0$. The bounds below also prove convergence to this value. Nothing needs to be tested on a zero-weight leg.

**Criterion.** $R_T(\lambda)=H_0$ for some finite $\lambda>0$ if and only if reduction preserves every active flattening rank. In this case equality persists for all larger $\lambda$. The criterion concerns ranks of flattenings, even when the global entropy value drops after reduction.

## Full ranks give an explicit threshold

Lift a minimizing residue basis to an integral isometry over a finite unramified extension. Fix this lift and let $q^*$ maximize $A$ on its unit entries. Every active coordinate occurs there by the rank hypothesis. Every active marginal $p_i=q_i^*$ is strictly positive. Otherwise mixing in a missing coordinate gains a positive multiple of $-t\log t$ against losses of order $t$.

For an entry $e$ write $c_e=-\log|t_e|_v$ in this lift, ignoring zero entries, and set
$$
 w_e=-\sum_{i\ {\rm active}}a_i\log p_i(e_i),\qquad
 B_T=\max_{0<c_e<\infty}\frac{(w_e-H_0)_+}{c_e}.
$$
An empty maximum is zero. First variation toward any unit entry gives $w_e\le H_0$ there. For any law $q$ on the nonzero entries we have
$$
 A(q)-\lambda\sum_e q_e c_e
 =\sum_e q_e(w_e-\lambda c_e)-\sum_{i\ {\rm active}}a_i D(q_i\Vert p_i).
$$
Thus for $\lambda\ge B_T$ the fixed basis gives at most $H_0$. The opposite inequality holds even after taking the infimum over extensions. The threshold is exact for this basis by the same first variation. A different lift might improve it for the full price.

A coarser sufficient threshold is $(b-1)H_0/(-\log|\pi|_v)$ for $b$ active legs and a ground-field uniformizer $\pi$. Each coordinate appears in a unit edge, so each nonnegative summand of $w_e$ is bounded by $H_0$. The lift is unramified, so each positive cost is at least $-\log|\pi|_v$.

## Losing a rank forces a strictly positive tail

Suppose reduction loses rank on leg $i$. Let $m_i$ be the maximum magnitude of a full-row minor of that flattening **before** reduction, and let $C_i=-\log m_i$. Then $0<m_i<1$ and
$$
 \boxed{\quad R_T(\lambda)-H_0
 \ \ge\ a_i\log\!\left(1+\exp\left[-(H_0+\lambda C_i)/a_i\right]\right)>0 .\quad}
$$
Indeed $m_i$ is unchanged by isometries, including after any finite extension, by Cauchy–Binet in both directions. Work in any such basis. The reduced rows are dependent, so some row $j$ can be cleared by adding other rows to it. This invertible residue operation leaves the other rows unchanged. Hence the original unit entries outside $j$ already carry a law of value at least $H_0$. The deleted row in the original characteristic-zero array contains an entry of magnitude at least $m_i$ by expansion of a maximizing minor.

Mix the unit law with mass $t$ at this entry. On leg $i$ the two parts have disjoint support, giving the extra binary entropy $h_2(t)$. On other legs use concavity. The objective is at least $(1-t)H_0+a_i h_2(t)-\lambda t C_i$. Maximizing over $t$ gives the displayed bound uniformly over all bases. This uniformity rules out equality even if the infimum over extensions is not attained.

For comparison, a fixed unramified lift as above always yields
$$
 R_T(\lambda)-H_0\le W\log(1+\exp[(H_{\max}-H_0-\lambda c)/W]),
 \qquad H_{\max}=\sum_i a_i\log d_i,\quad c=-\log|\pi|_v,
$$
where the dimension sum is over active legs. Split any law by the indicator of nonunit entries. If their mass is $t$, each marginal entropy is at most the conditional entropy plus $h_2(t)$. The cost is at least $tc$. Optimize in $t$. The two exponential bounds need not have the same decay rate.

## Products and tests

If both factors reach their respective limits at the same $\lambda$, **product equality holds there**. Indeed the product basis upper bound and the unit-entry lower bound give
$$
 H_0(T)+H_0(U)=H_0(T\otimes U)
 \le R_{T\otimes U}(\lambda)\le R_T(\lambda)+R_U(\lambda).
$$
The first step uses [Barez, Theorem B](https://hexagonmath.org/pdf/2612.01299v1) at normalized weights $a_i/W$ over the residue field. The right end now equals the left. The reference norms multiply, so the unnormalized prices add too. In particular full active ranks for both reductions suffice for every $\lambda\ge\max(B_T,B_U)$. This product conclusion depends on the cited theorem. The criterion for each factor does not.

* For the binary family considered in [the transition note](transitions.md) at unit sides, the three singleton entries give $p_i(1)=1/3$. An entry with $k$ ones has $w_e-H_0=(k-1)\log(2)/2$. For $T_c=100+010+001+c\,111$ with $c=3$ over 3 or $c=2+i$ over $(2+i)$, the displayed basis gives $B_T=\log 2/(-\log|c|_v)$.
* For $c=1$ over $(1+i)$ use the basis $(e_0+e_1,e_1)$ on all three legs. The singleton, doubleton and triple coefficients are $1,-2,4$, respectively. Here $B_T=1/2$. The full price reaches its limit there by the exact binary formula. In particular its tensor square is additive for $\lambda\ge1/2$ despite loss of entropy after reduction.
* The diagonal wire $(1,\pi)$ loses rank. The exact excess is $w\log(1+\exp(-\lambda c/w))$ where $w$ is the distance between its endpoints. This is strictly positive at every finite parameter, consistent with the criterion. The wire is nevertheless tensor-additive. The criterion classifies attainment of the limit, not all instances of tensor additivity.

The product theorem in the [main paper](paper.pdf) handles the intermediate interval independently of plateau attainment.
