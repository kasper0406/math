# Same retention, different attainable log loss

[Clock intervention](CLOCK.md) · [Exhaustive numerical checks](check_loss.py)

Take $d=16$ and $4d$ writes of independent fair signs at distinct symbolic addresses in uniform random order. A query names the symbol at lag $d$ or $2d$ with equal probability independent of the order and values. It reveals no position. All reads occur after the last write at a common time. Let $p$ be a fixed unit vector, and let $U$ be an orthogonal matrix with $U^dp=sp$, $s\in\{-1,1\}$, such that $p,Up,\ldots,U^{d-1}p$ are orthonormal. Keys $k_i=U^ip$ depend only on position. For a state starting at zero, update by
$$
m_i=a(I-\beta k_i k_i^\top)m_{i-1}+\beta k_i v_i,
\qquad a\in(0,1],\quad \beta\in(0,1].
$$
The decay and write gates are **constant**, independent of addresses. Allow a linear read of the final state with arbitrary real coefficients depending only on the requested symbol. No other access to order or values. Bias terms cannot help by sign symmetry. The four-write local retention in the earlier experiments is identically one in both cases. In fact every window of length at most $d$ attains the orthogonal bound.

**Claim.** With negative log likelihood for a binary sign $Y$ and logit $z$ equal to $\log(1+e^{-Yz})$, the minimum expected loss at $s=-1$ equals the binary entropy $h(3/4)=\log 4-\frac34\log 3\approx0.562335$ nats. At $s=+1$ an achievable expected loss is at most $\log2-107/512\approx0.484163$ nats. Both settings can attain 75% sign accuracy, which is maximal for this experiment.

**Proof.** Write $x_1,\ldots,x_4$ for the values at lags $d,2d,3d,4d$. Only those writes hit the line of the first write. Each older write is diminished relative to the next by a factor $\tau=a^d(1-\beta)$ and multiplied by $s$. Absorb $\beta a^{d-1}$ into the read coefficient. Conditional on the queried symbol, any logit is
$$
z=c(x_1+s\tau x_2+\tau^2 x_3+s\tau^3 x_4)+N,
$$
where $N$ depends on other signs, is independent of these four, and has mean zero. The query symbol is itself independent of the requested lag and all signs. This follows from drawing a uniform ordered list of distinct symbols and independently drawing all signs and the requested lag. Thus conditional on the symbol, $Y$ is an equal mixture of $x_1,x_2$. Even knowing all values in order without the symbol permutation, the best sign decoder is right whenever $x_1=x_2$ and has success one half otherwise. Keeping just $x_1$ attains $3/4$, available for either sign of $s$ by setting $\beta=1$.

Set $f(z)=\log(2\cosh(z/2))$. For each queried symbol the expected loss equals
$$
\mathbb E f(z) - c(1+s\tau)/4.
$$
For $s=-1$, Jensen conditional on $x_1$ bounds this below by $f(c)-|c|/4$, minimized at $|c|=\log 3$. Set $\beta=1$, $N=0$, $c=\log 3$ to realize equality. With open sigmoid gates this is an infimum.

For $s=+1$, take $a=1$, $\beta=1/2$, $c=1$, $N=0$, or equivalently any $a,\beta$ with $\tau=1/2$ and appropriate read scaling. Then $\mathbb E z^2=1+1/4+1/16+1/64=85/64$. Since $f''\le1/4$ and $f'(0)=0$, the expected loss is at most
$$
\log 2 +85/512-3/8=\log 2 -107/512.
$$
This is strictly below $h(3/4)$, since $\frac34\log 3-\log 2=\tfrac14\log(27/16)\le11/64<107/512$ by $\log u\le u-1$. The numerical loss of this explicit choice is about 0.47023 nats. This proves the claimed separation.

For either wrap sign, achieving 75% with strictly open gates is also possible. Any sufficiently small $\tau>0$ has $\tau+\tau^2+\tau^3<1$, so $\operatorname{sign}(z)=x_1$ for $c>0$ and $N=0$. Replacing $4d$ by $nd$ for integer $n\ge2$ changes the displayed sum into an $n$-term geometric series with the same $s=-1$ lower bound and $\mathbb E z^2\le4/3$ at $s=+1$, giving nearly the same strict separation.

The actual learned models include address-dependent gates and sometimes content-dependent keys. They are outside this constant-gate theorem. The sign of the clock alone is insufficient to predict whether training finds an optimal decoder. A nonlinear decoder or any positional cue can also change the problem. Classical cyclic memory and positional rotations are prior art. No general novelty or benchmark claim is implied.
