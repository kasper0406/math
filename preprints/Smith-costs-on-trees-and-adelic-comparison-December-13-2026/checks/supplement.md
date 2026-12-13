# A matched-law example over the Gaussian rationals

On the path $A$–$B$–$C$–$D$ of lengths $(1,2,1)$ let $\alpha=3(2+i)$ and take the four-qubit coefficient tensor

$$
 X=e_{0000}+e_{0011}+\alpha^2 e_{0110}+\alpha^3 e_{1010}.
$$

## The exact law

Use the [matrices U and V](README.md) with $E_j=\operatorname{diag}(1,\alpha^j)$. Across $AB\mid DC$ the matrix is $(E_1\otimes I)U E_2 V^\top$. The pairings from left to right have coefficients $(1,\alpha)$, $(1,\alpha^2)$ and $(1,1)$ respectively. The vertex supports glue to the following matched labellings. The edge word lists the left, **middle** and right labels in this order.

| Edge word | Physical word | Coefficient |
|---|---|---|
| 000 | 0000 | $1$ |
| 001 | 0011 | $1$ |
| 010 | 0110 | $\alpha^2$ |
| 110 | 1010 | $\alpha^3$ |

At a finite place put $t=|\alpha|_v\le1$ and $s=t^\lambda/(1+t^\lambda)$. Let $u,m,d$ be the probabilities that each respective edge label is one. The matched objective is

$$
 h(u)+2h(m)+h(d)+\lambda(u+2m)\log t.
$$

Here $h$ is binary entropy in natural units. The separate Gibbs maximizers are $(u,m,d)=(s,s,1/2)$. These are jointly feasible because $s\le 1/2$. In table order their unique law is $(1/2-s,1/2,0,s)$. Thus this matched maximum equals $3\log(1+t^\lambda)+\log 2$.

To check that no other matched bases lower the answer, use the local balance criterion of the note. For $t<1$, the two active lists at the $U$ vertex are equal and strictly decreasing. Its two matched diagonal coordinates remain nonzero under both adapted changes by the [triangular calculation](README.md). At $V$ the high-mass column has full leaf rank and the low mass is at most $1/2$, so the same balance proof applies. At $t=1$ all lists are uniform. The physical $B=0$ slice at $U$ is the identity and the $C=1$ slice at $V$ is the swap matrix. An invertible slice stays invertible in all bases, so a permutation in its determinant gives the required uniform law. The terminal vertices have full-rank identity cores. This proves for every finite place and every $\lambda>0$

$$
 P_v(X)=3\log(1+t^\lambda)+\log2.
$$

In particular $H(X)=4\log 2$ by the geometric limit. It also follows directly by projecting $B$ onto coordinate 0 and $C$ onto coordinate 1. This gives a rank-two wire between $A,D$ at distance 4, while all three original cut ranks are two.

## Local weights and the product formula

Over $K=\mathbb Q(i)$, absolute values restrict to $|p|_v=p^{-1}$ and $n_v=[K_v:\mathbb Q_{v_0}]/2$. The archimedean place has the ordinary complex modulus and weight one. Five splits as $(2+i)(2-i)$ and $3$ is inert since $-1$ is not a square modulo three. In particular $|3|_{(3)}=1/3$ even though the residue field has nine elements.

| Place | Weight | $\lvert\alpha\rvert_v$ | $\exp(P_v)$ at $\lambda=2$ |
|---|---:|---:|---:|
| $(2+i)$ | $1/2$ | $1/5$ | $35152/15625$ |
| $(2-i)$ | $1/2$ | $1$ | $16$ |
| $(3)$ | $1$ | $1/3$ | $2000/729$ |
| All other finite places | as above | $1$ | $16$ |

The squared product formula for $\alpha$ reads $45\cdot(1/5)\cdot(1/3)^2=1$. At $\lambda=2$ the archimedean contraction bound gives $e^{P_\infty}\ge\|X\|_2^2=2+45^2+45^3=93152$. Consequently

$$
 \exp\left(2\sum_v n_v(P_v-H)\right)
 \ \ge\ (93152/16)^2(13/25)^3(5/9)^6>1.
$$

This verifies the global comparison for this example without solving the complex optimization.

## Exact count check

Run `python3 -B supplement.py`. The [script](supplement.py) computes the three Gaussian prime valuations, verifies the product formula and the lower certificate, and checks all 4,079 count vectors across the six combinations of $\lambda\in\{1,2\}$ and the displayed primes. For each combination the denominator $n$ is the least one realizing the Gibbs marginals. If a binary count has $k$ ones, the entropy factor after exponentiation to power $n$ is $n^n/(k^k(n-k)^{n-k})$ with $0^0=1$. Thus every comparison is exact. The count check uses the displayed matched basis. The proof for real laws and other bases is the argument above.
