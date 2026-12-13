# Finite-place path checks

Run these commands in this directory with Python 3.11 or later, standard library only. Keep assertions enabled.

~~~sh
python3 -B path.py
python3 -B hall.py
python3 -B directions.py
~~~

[Saved output](results.txt) · [Smith and gauge checks](path.py) · [Support checks](hall.py) · [First variations](directions.py)

All tests use integer or rational arithmetic. The scripts compare exponentiated prices and dimensionless derivatives. They never approximate logarithms. A finite list of gauges cannot certify an infimum over arbitrary extensions. The [Gaussian rational example](supplement.md) separately checks a global lower certificate and 4,079 count vectors. Run it with `python3 -B supplement.py`.

Run `python3 -B wire.py` to compare ground-field and ramified diagonal factorizations of a rank-two wire at three primes. This is a finite check of the displayed examples in Section 6. The proof there also excludes improvements by nondiagonal matrices and treats irrational length ratios.

## Examples

Take the path $A$–$B$–$C$–$D$ with lengths $(a,b,c)$, each 1 or 2, and $\lambda=2$. Use $|p|=1/p$ for a rational prime $p$. Give all four sites two coordinates. Work across $AB\mid DC$ with the leaf index first on each side. Transposing the order of the last two factors is isometric. Define two matrices by listing their columns

$$
 U=(e_{00},e_{10}+e_{01}),\qquad V=(e_{00}+e_{11},e_{01}).
$$

Write $E_s=\operatorname{diag}(1,p^s)$. The two inputs are

$$
 X=(E_a\otimes I)\,U E_b V^\top,\qquad Y=V E_{2b} V^\top.
$$

The middle flattenings have rank two. On $X$ use leaf maps $E_a,I$ and on $Y$ use $I,I$. The stripped middle matrices have Smith exponents $(0,b)$ and $(0,2b)$ since both $U,V$ have unit maximal minors. The proposed costs $\exp(P)=N^2$ of these realizations are

$$
 (1+p^{-2})^{a+b}2^c,\qquad 2^{a+c}(1+p^{-4})^b
$$

respectively. The grouped pair $XX$ has a tie between the two middle exponents $b$ in $(0,b,b,2b)$. The unequal product $XY$ has four distinct middle exponents $(0,b,2b,3b)$.

For the individual inputs the filtered balance test is transparent over any residue extension. At the $U$ vertex, the leaf and middle lists both have masses proportional to $(p^2,1)$. Write the higher mass first. Each adapted change acts on coefficients by an invertible lower triangular matrix. For the leaf and middle use matrices with rows $(d,0),(e,f)$ and $(g,0),(h,j)$ respectively. The two diagonal entries in the active indices, regarded as passive vectors, are $dg\,e_0$ and $(eh+fj)e_0+ej\,e_1$. Neither vanishes. The diagonal law works. At the $V$ vertex, the leaf mass is uniform and the higher-mass middle column has full leaf rank. After every adapted change it meets both leaf coordinates, while the other column meets at least one. Its lower mass is at most $1/2$, so assign it to one neighbor and fill the remaining demands from the first column. Physical leaf vertices present no constraint since their maps are injective. This verifies the single-factor hypotheses of the balance criterion in the note.

## Gauge and support searches

[The gauge script](path.py) tests the two inputs and their two indicated products above 2, 3 and 5, with lengths $(1,2,1),(2,1,2),(1,1,2)$. These are rational lifts, valid also in $\mathbb Q(i)$ under the stated normalization. They do not sample all coefficients of its completions. A middle gauge mixes the columns by an invertible matrix on one side and its inverse transpose on the other. The sampled gauges use integer shears and power offsets from $-2$ to $2$. Each trial compares the explicit cost at root $B$ against the exact optimized middle Smith cost with those leaf maps fixed. There are 864 middle-only tests and 864 joint tests, plus identity checks. An independent calculation by all minors verifies the pivot implementation on 180 matrices.

[The support script](hall.py) uses the reductions over $\mathbb F_2$ with lengths $(1,2,1)$. In each side matrix the two active indices are a leaf and the middle bond. Passive entries only decide which edges of the support graph are present. To test a coupling of leaf masses $p_i$ and middle masses $q_j$, check that every leaf subset has at least its demanded mass among its neighbors. This weighted Hall condition is equivalent to feasibility by max flow. The code enumerates every adapted leaf basis and minimizes neighbor mass over every adapted middle basis separately for each subset. Equivalence of the universal quantifiers permits caching this minimum by the span of the restricted rows. Across the four examples this covers 5,234,728 pairs of bases, counting each side separately, via 616,380 subset tests. This is exhaustive over the indicated finite field only.

The same minimum has a second computation. List the restricted columns in decreasing $q_j$ order. A basis change can add higher-mass columns to a lower-mass column, and mix ties. At each strict boundary, the support size in the prefix is at least the rank of the prefix. Keeping the first independent columns by elimination and zeroing the others attains all those bounds at once. Thus summing the weights at rank increases gives the minimum neighbor mass. The script compares both computations.

## First variations and negative controls

[The derivative script](directions.py) computes Smith exponents in units of $1/64$ at 2. A tilted integer matrix has entries $2^{t(z_i+w_j)}M_{ij}$ for $t=1/64$, where all offsets lie in $[-3,3]$. Every minor scales by the sum of its selected offsets. For ranks $k\le4$, the difference between two shifts is at most $12k\le48$. Distinct initial integral valuations therefore cannot cross on this interval. Secants recover the **exact one-sided slopes of the ordered log singular numbers**, to which the initial Gibbs masses are applied. A secant of the whole nonlinear price would not give its derivative.

* For 200 square pairings, compare two-ended slopes with separate one-ended slopes at all strict gaps and full rank. Check the weighted sums for two edge lengths. For the identity of size two under opposite single-coordinate expansions, the largest log singular number has slope 1, while the sum of the two one-ended top slopes is 2, in units of $\log 2$. The full power sum still has additive first variation.
* For 400 compressed paths, compare the direct middle Smith derivative to two separate maximum-weight row-basis calculations at the strict gaps. Also enumerate all adapted middle bases and minimize the weighted column maxima. Elimination in decreasing row test weight gives the same answer because these adapted column operations minimize the number of columns reaching each upper row threshold simultaneously. Both single-sided contributions, after adding the respective leaf derivative, must be nonnegative.
* For an unbalanced control take $U E_b V^\top$ with both leaf maps initially identity, $p=2$ and lengths $(1,2,1)$. Hall fails on the left. Changing the first leaf to $E_t$ gives initial price derivative $-3/10$ in units of $2\log 2$. The finite shift to $E_1$ multiplies the exponentiated cost by $9/10$.

All random choices use fixed seeds. No outputs depend on the machine clock.
