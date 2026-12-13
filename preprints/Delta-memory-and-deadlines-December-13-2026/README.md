# When does a delta memory beat a cache?

13 December 2026 · [Paper](paper.pdf) · [Source](build/paper.tex) · [Checks](checks/check.py) · [Lean scope](../../lean/docs/005.md) · [Prior work](NOVELTY.md)

**What matters is which item must be read, and when.** A cache that stores whole values is optimal for one read deadline in the model below. If the read can come at two different times, mixing values can beat the best cache even when it knows the workload. The paper gives a sharp ratio for hard writes. Separate experiments test what timing and the signed response can tell us about learned models.

## Theorem and limits

Consider independent standard Gaussian values, a fixed decay sequence, and the rank-one gated delta update in the paper. Plan the keys and gates before seeing values or the actual request. A single random request names the item and deadline. At that deadline the decoder observes the state with independent isotropic Gaussian noise of variance $v>0$ per coordinate. Reward is the weighted reduction in mean squared error. The offline cache has $d$ slots, the same decay and read noise, and can skip or overwrite but cannot reload.

| Status | Result |
|---|---|
| Proved | With one deadline or no decay the optimal reward equals the cache reward. |
| Proved | For keys on fixed coordinate axes, fractional gates never help on any workload exactly when $v\ge1/8$. |
| Refuted | Whole-item caching is always optimal. With two slots and $v=1$ the example earns $998/481$ against $2$ in common reward units. |
| Proved | For any $d\ge2$ and $v>0$ some hard non-axis schedule beats every soft axis schedule. |
| Proved | Two adjacent deadlines suffice to approach the worst ratio for each class. |
| Open | Exact worst ratio for unrestricted soft gates at fixed $d>1$ and $0<v<1/8$. Section 5 gives upper and lower bounds and proves strictness of the upper bound here. |

For hard writes the sharp worst-case ratio to the cache is

$$
1+(1-1/d)(\sqrt{1+v}-\sqrt v)^2.
$$

This also holds for unrestricted gates if $v\ge1/8$. The worst case allows very unequal request probabilities. A good relative gain can correspond to a tiny absolute reduction in error. The key proof step bounds the best **future** normalized response of every past item through a common time cut. An integral interval flow converts these bounds into a single feasible cache schedule.

## Two experimental tests

* [Binary retrieval](retrieval/) and [clock intervention](retrieval/CLOCK.md). Two fixed positional clocks have identical retention of recent writes but differ in [attainable logistic loss](retrieval/CLOCK_PROOF.md) under constant gates. With learned gates and a hidden lag of 16 or 32, the cyclic variant gained 23.88 accuracy points over signed phase. Doubling width and length yielded a 23.83-point gain. Dense Gated DeltaNet won under uniformly distributed lags in that clock study. The improvement concentrates on the nearer item.
* [Byte language modeling](lm/) and [notebook](lm/study-full.ipynb). The primary phase advantage over a Selective RoPE adaptation weakened to an inconclusive difference in eight fresh seeds. The cyclic change did not improve mean language loss. A signed logit response predicted a local value-removal effect much better than scalar retention. The ordinary loss gradient came close.

The experiments comprise 544 synthetic CPU fits and 180 A100 fits. The theoretical model gives the decoder the requested index and a noisy whole state. The synthetic read hides the lag and the language models learn contextual routes. Neither empirical result follows from the cache theorem. These studies provide no evidence of a general state-of-the-art improvement.

## Verification

Run the following from this directory. The paper checks use Python 3.12 and NumPy 2.4.4. They include exact rational arithmetic, floating-point matrix recurrences, exhaustive small cache schedules and randomized comparisons with dynamic programming. They supplement the proofs. Lean 4.19 checks only the scalar inequalities and two induction identities.

~~~sh
python paper/checks/check.py
(cd paper/build && pdflatex paper.tex && pdflatex paper.tex)
python lm/report.py
(cd retrieval && python report.py && python clock_report.py && python wide_report.py)
~~~

The saved [check output](checks/results.txt) and each experiment directory document the verification boundary. For retraining use fresh copies to keep the archived records intact. Public data are fetched by pinned revision and digest on the GPU. The research note and code are AI-assisted and have not undergone external peer review. Corrections and pointers to earlier work are welcome.
