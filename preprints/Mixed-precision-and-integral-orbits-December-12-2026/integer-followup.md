# Integral orbits and the cost of bounded rank-one summands

For the rank-four pencils defined in the mixed powers section below with even positive $m$, the exact minimum of the Euclidean growth factor over the whole Gaussian integral orbit of the grouped $k$th power is
$$
  \boxed{[4\sqrt{1+m^2}]^k.}
$$
For $m=6$, every decomposition of every such representative into $R$ rank-one tensors with each summand bounded entrywise by one satisfies
$$
  R\ \ge\ (37/2)^{k/2}\ >\ 4^k
  \qquad(k\ge1).
$$
Here $4^k$ is the exact unrestricted rank. This bound applies even to complex factors. External scalar weights must be counted in the size of each summand.

The growth factor and its connection to tensor nuclear norm are from [Dai and Lim](https://arxiv.org/abs/2207.08769). For matrix pencil equivalence see [Chitambar, Miller and Shi](https://arxiv.org/abs/0911.1803). The argument below proves an integral-orbit statement directly from the pencil determinant and the product formula. It avoids the general tensor product theorem for local rates. No priority claim is intended.

## A general frame lemma

Let $U=[u_1,\ldots,u_N]\in\mathbb Z[i]^{r\times N}$ satisfy
$$
 \|u_j\|_2^2=s>0,\qquad UU^*=(Ns/r)I_r .
$$
At each finite place of $\mathbb Q(i)$ suppose there is a distribution on $r$-column bases with unit determinant at that place, in which each column has inclusion probability $r/N$. A partition into such bases suffices. Set
$$
 T_U=\sum_{j=1}^N u_j\otimes e_j\otimes e_j.
$$
Let $S$ have Gaussian integer entries and be equivalent to $T_U$ under complex invertible maps on the three legs. For any one of its three flattenings $M$ with $d$ rows, the row volume satisfies
$$
 \boxed{\quad\sqrt{\det(MM^*)}=\prod_{\ell=1}^d\sigma_\ell(M)
 \ \ge\ (Ns/d)^{d/2}.\quad} \tag{1}
$$
All three bounds are attained simultaneously by $T_U$, whose respective row Gram matrices are $(Ns/r)I_r,sI_N,sI_N$.

**Finite places.** By polynomial solvability over an algebraically closed field, adjoining inverses of determinants in the system, we can take $S=(A\otimes B\otimes C)T_U$ over a number field $K$ containing $i$. Use absolute values extending the usual ones on $\mathbb Q$ and weights $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$. Write
$$
 \delta_v=|\det A|_v^{1/r}|\det B\det C|_v^{1/N}.
$$
Contract the first leg of $S$ against indeterminates $x$. Its determinant polynomial is $\det B\det C\prod_j x^tAu_j$. The maximum coefficient norm is multiplicative at finite places, by scaling each factor to norm one and reducing modulo the maximal ideal. Expanding the determinant gives
$$
 1\ge\|S\|_{\max,v}^N
   \ge|\det B\det C|_v\prod_j\|Au_j\|_{\max,v}
   \ge\delta_v^N.
$$
For the last inequality each unit basis $J$ gives
$\prod_{j\in J}\|Au_j\|_{\max,v}\ge|\det A|_v$. Average its natural logarithm over the bases. Unit determinants remain units after extending the field.

**Infinity.** Since $\sum_v n_v\log\delta_v=0$, some complex embedding has $\delta_v\ge1$. The embedded $S,U$ are the originals or their conjugates, with identical respective singular spectra for all flattenings.

For arbitrary complex invertible maps on the embedded $T_U$, the transformed Frobenius norm is at least $\sqrt{Ns}\,\delta_v$ using the determinants of those maps. Indeed, take singular value decompositions of the three maps. Discard output unitaries and rotate $T_U$ by the input unitaries. Its squared entry magnitudes divided by $Ns$ form a probability law with each one-leg marginal uniform, by the three Gram identities. The transformed squared norm divided by $Ns$ is the expectation of the product of the three squared singular values indexed by this law. Weighted AM–GM gives at least $\delta_v^2$.

Now postcompose on the selected leg by
$$
 P=(\det MM^*)^{1/(2d)}(MM^*)^{-1/2}.
$$
The flattening has full row rank, and $\det P=1$. The norm bound persists, while $\|PM\|_F^2=d(\det MM^*)^{1/d}$. This proves (1).

## Consequences for algorithms

AM–GM gives $\sum_\ell\sigma_\ell(M)^p\ge d(Ns/d)^{p/2}$ for every $p>0$. Taking $p=2$ recovers the exact minimum squared Frobenius norm $Ns$. Taking $p=1$ on leg B gives a bound for any finite complex decomposition $S=\sum_t x_t\otimes y_t\otimes z_t$,
$$
 \Gamma=\sum_t\|x_t\|_2\|y_t\|_2\|z_t\|_2
 \ \ge\ \|M_B\|_*\ \ge\ N\sqrt{s}.
$$
The first inequality is the triangle inequality for the matrix nuclear norm applied to rank-one flattenings. The defining expansion of $T_U$ realizes equality in $N$ terms, also the minimum number by flattening rank. Hence the minimum tensor nuclear norm over integral representatives and the minimum growth factor for rank-optimal algorithms over those representatives both equal $N\sqrt{s}$.

More generally allow $S$ in the same complex orbit with $DS$ Gaussian integral for some nonzero $D\in\mathbb Z[i]$. Put $b_t=\|x_t\|_\infty\|y_t\|_\infty\|z_t\|_\infty$, the largest absolute entry of the whole $t$th summand. Applying the bound to $DS$ gives
$$
 N\sqrt s\le |D|\Gamma\le |D|N\sqrt r\sum_t b_t,
 \qquad |D|R\max_t b_t\ge \sqrt{s/r}.
$$
This quantifies the tradeoff with a common denominator. It gives no circuit lower bound with freely reusable additions, no obstruction with free unbounded scalar weights, and no lower bound on actual floating-point error.

## Mixed grouped powers

The hypotheses persist under Kronecker products. Norms and Gram matrices tensorize. Independently sample bases at the same place in each frame and use their Cartesian product. The associated matrix is a Kronecker product with unit determinant, and inclusion probabilities multiply. All maps on the grouped legs remain allowed.

For the frame with rows $(1,1,m,-m)$ and $(m,-m,1,1)$, $m$ even and positive, use the partition $(12)(34)$ when $2m$ is a unit, and $(13)(24)$ otherwise. The first determinants are $\pm2m$ and the second are $1-m^2$.

**Odd parameters require a correction.** When $m$ is odd and positive, the columns coincide modulo two. Change basis on the first leg by
$$
 A_0=\tfrac12\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
The resulting frame is integral, with squared column norms $(1+m^2)/2$ and scalar row Gram matrix since $A_0^* A_0=I/2$. The same partitions now give determinants $\pm m$ and $(m^2-1)/2$. Use the former wherever $m$ is a unit and the latter everywhere else. This proves sharpness of the correction. For odd $m$ the minimum squared Frobenius norm is $[2(1+m^2)]^k$, a factor $2^k$ below that of the initial power.

For any product with positive integer parameters $m_1,\dots,m_k$ this gives
$$
 r=2^k,\quad N=4^k,\quad s=\prod_{j=1}^k\frac{1+m_j^2}{\gcd(2,1+m_j^2)}.
$$
With all $m_j=6$ and $D=1$, the ratio of the bounded-summand count to unrestricted rank is at least $(37/32)^{k/2}$. Among positive even parameters, six is the first for which this particular estimate yields an exponential gap. Exact optimal bounded-summand counts remain open here. For the original power one upper bound is $(4m)^k$, by writing each original $u_j$ as a sum of $m$ vectors with entries in $\{0,\pm1\}$ and expanding.

## Reproduction

Run `python3 checks/integer_followup.py` with the standard library. The [checks](checks/integer_followup.py) use integer arithmetic on selected frames, modular bases and explicit grouped changes of basis. They test examples only. The product formula and volume proof above establish the uniform bounds.
