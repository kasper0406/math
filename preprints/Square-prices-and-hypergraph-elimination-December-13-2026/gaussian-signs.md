# Does the rank threshold preserve prediction accuracy?

13 December 2026. A separate calculation for review. No priority claim or Lean verification.

The [square theorem](README.md#what-the-rank-constraint-buys) optimizes a spectral score on copied matrices. One cannot read off an accuracy-preserving rank for a neural network layer from that theorem. Here is a task for which the best possible accuracy at the proposed rank can be calculated exactly.

## Model and answer

Let $X$ have $N$ independent standard normal coordinates. A fixed real linear map $A$ of rank at most $r$ is the only access to $X$. Allow **any measurable decoder** of $AX$ to predict the signs of all coordinates. Score the expected fraction correct. Training may select the map and the decoder before a fresh test point is drawn. There is no bypass around the linear measurement.

Write $f(u)=\arcsin\sqrt u$. For $0\le r<N$ the maximum is

$$
\frac12+\frac{1}{\pi N}
\max_{0\le j\le r,\ j\ \mathrm{integer}}
\left[j\frac\pi2+(N-j)f\left(\frac{r-j}{N-j}\right)\right].
$$

Full rank gives accuracy one. For $N=1024$ and $r=135=\lceil N^{1/\sqrt2}\rceil$, the optimum is $1/2+f(135/1024)/\pi$, about **61.83%**. The square plateau therefore cannot serve as a universal compression rule. Conversely, if only the first $r$ signs matter, directly observing those coordinates gives perfect accuracy.

## Proof

1. **Optimal decoder.** Observing $AX$ is equivalent to observing $PX$ for the orthogonal projection $P$ onto the row space. The residual $(I-P)X$ is independent of $PX$ and has a symmetric Gaussian law. Thus the optimal prediction at coordinate $i$ is the sign of $(PX)_i$, with arbitrary tie breaking. Its correlation before thresholding with $X_i$ is $\sqrt{P_{ii}}$ when $P_{ii}>0$. By rotational symmetry two Gaussian linear forms disagree in sign with probability equal to the angle between their directions divided by $\pi$. This gives accuracy $1/2+f(P_{ii})/\pi$, including the zero case by chance prediction.

2. **Optimization.** We can extend a smaller row space to dimension $r$ without losing information. The diagonal entries $u_i$ lie in $[0,1]$ and sum to $r$. Maximize $\sum f(u_i)$ under these constraints alone, choosing a maximizer with as many ones as possible. Among two unequal entries $x<y<1$, the change in the sum as the smaller entry is increased at fixed pair sum has derivative $f'(x)-f'(y)$, where $f'(u)=1/(2\sqrt{u(1-u)})$. If the pair sum is less than one this is positive up to equality, since $y(1-y)-x(1-x)=(y-x)(1-x-y)$. Continuity includes $x=0$. If it is greater than one the derivative is negative, so pushing the larger entry to one improves the objective. For pair sum one the objective is constant and replacing the pair by zero and one increases the number of ones. Thus all entries below one are equal. This gives the displayed upper bound.

3. **Attainment.** Keep $j$ coordinates exactly. On the remaining $m=N-j$ coordinates take a real orthonormal Fourier subspace of dimension $d=r-j<m$. Select $\lfloor d/2\rfloor$ complete sine-cosine frequency pairs from frequencies $1$ through $\lfloor(m-1)/2\rfloor$. Add the constant vector if $d$ is odd. Each pair contributes $2/m$ to every diagonal entry of its projector and the constant vector contributes $1/m$. The remaining diagonal is therefore constant at $d/m$. Each candidate in the maximum is achievable.

4. **The numerical example.** Put $q=135/1024$. The tangent to $f$ at $q$ dominates it on $[0,1/2]$ by concavity. Its value at one is $f(q)+\tfrac12\sqrt{(1-q)/q}>1/3+5/4>\pi/2$, using $\pi<22/7$. Convexity on $[1/2,1]$ then gives domination there too. Averaging proves that $j=0$ is optimal. The same argument applies for every smaller positive rank fraction since the tangent value at one decreases on $(0,1/2)$. In particular, at rank $\lceil N^{1/\sqrt2}\rceil$ accuracy tends to chance as $N$ grows.

The angle identity is classical, as in [Goemans–Williamson rounding](https://doi.org/10.1145/227683.227684). Related work studies [two-layer autoencoders](https://proceedings.mlr.press/v202/shevchenko23a.html) and [activation-aware compression](https://arxiv.org/abs/2403.07378). This calculation concerns fresh Gaussian inputs, a linear observation and coordinate classification. It says nothing about the training dynamics of residual networks or the effects of adapting an existing full-rank weight with a low-rank update.

Run `python3 -B checks/gaussian_signs.py` here. It checks small Fourier constructions and compares the finite formula against small discrete grids. The proof above establishes the continuous optimum.
