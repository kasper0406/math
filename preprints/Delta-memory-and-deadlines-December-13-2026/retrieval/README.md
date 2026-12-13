# When the requested delay changes, what predicts recall?

13 December 2026 · [Protocol](PLAN.md) · [Raw test results](test.jsonl) · [Per-run summary](runs.csv) · [Every lag](lags.csv) · [All comparisons](results.txt) · [Clock intervention](CLOCK.md)

**A high memory-retention score can coexist with chance recall.** In this controlled study a dense gated delta memory reached 70.25% accuracy after 64 writes, a selective rotation reached 70.30% and equal-energy phase keys reached 50.97%. The fully positional Fourier control retained four recent writes optimally and recovered only 50.70%. Adding static content coordinates rescued part of the deficit. The useful diagnostic for this task is how strongly the requested response comes through relative to all competing writes.

## Reduced task and comparison boundary

For each random list of 64 distinct symbolic addresses from a vocabulary of 128, write an independent random sign at each address. Read one of those addresses at time 64. We average over every possible read at that one time, sharing the same writes. Each read is counterfactual and does not change the state. Labels are balanced in distribution and chance accuracy is 50%. Training uses a new list per sample and no repeated-address updates. The repeated-content key orthogonality guarantee concerns a different case. At evaluation we also double the number of writes without retraining. [Sequence checks](check.log) verify exact lists are distinct across the splits and training seeds.

This is a test of the routing core with directly supplied addresses and values. The model learns embeddings and projections of symbolic addresses, and learns its gates. The signs never enter the routing. No language-model stack or implicit parsing of alternating key/value tokens is required. [Zoology](https://arxiv.org/abs/2312.04927) and [Eliciting the Recall Capacity of Linear Attention](https://arxiv.org/abs/2611.32969) motivate evaluating associative recall, but this experiment does not reproduce either benchmark. [Linear Attention Has Superlinear Capacity](https://arxiv.org/abs/2612.03155) also distinguishes typical and best-achievable memory. These runs do not establish an architecture's maximum.

For each projected unit key $k_i$ the recurrent state is a 16-vector
$$
 s_i=a_i(I-\beta_i k_i k_i^\top)s_{i-1}+\beta_i k_i v_i.
$$
These updates implement the [Gated DeltaNet](https://arxiv.org/abs/2412.06464) recurrence in a reduced setting. Both gates are sigmoid functions of the current address. A unit query reads a scalar, multiplied by a learned positive logit scale. The phase arm uses [half-step frequencies and bounded key phases](CLOCK.md) with scale 1. The [RoPE](https://arxiv.org/abs/2104.09864) baseline rotates unit query and key pairs with the geometric base 10000. The hybrid concatenates eight freely normalized static coordinates with eight phase coordinates, each subvector scaled by $1/\sqrt{2}$. The [Selective RoPE](https://arxiv.org/abs/2511.17388) adaptation follows the authors’ [positional configuration](https://github.com/timurcarstensen/selective-rope/blob/d12e82503de1b5062870bd52ded9b4f364ce0ad3/configs/language_modeling/model/position_embedding/selective_rope.yaml). It takes a normalized input, two bias-free linear projections 48→32→8 and a causal width-four depthwise convolution with no activation. Rotate split-half pairs by the cumulative output times the base-500000 frequencies. We use a simplified CPU core with unit read scale before the learned logit multiplier and Euclidean normalization by the larger of the norm and $10^{-8}$. This is a reduced adaptation, without the authors’ training kernel or full architecture. Its read includes the increment of the query following the write prefix. It has additional clock state. All other Q/K projections are tokenwise. No short QKV convolution, residual stream or post-read normalization. The attention arm uses softmax of learned-temperature cosine scores with a full cache, so it has a much larger memory budget. At 64 writes this direct cache consists of 64 keys and values, totaling 1,088 scalars. The ordinary delta arms have 7,875 allocated parameters, selective 9,699 and attention 7,876. Some rows are inactive, including the fixed control's raw key projection and the attention gate projection.


## Held-out accuracy

Separate selection over three rates × two development seeds per arm minimized final cross-entropy on 256 validation sequences. The largest rate won in four arms, so the grid need not bracket the optimum. Train 480 updates per run, batch 16 and score all 64 possible reads. Evaluate 10 fresh seeds over a common set of 1,024 held-out lists per length. Each test row below averages over seeds. The 128-write task tests transfer with no tuning. Costs are summed training-loop elapsed times across concurrent jobs, divided by runs in that arm, excluding evaluation and setup.

| Memory | Peak | Accuracy, 64 writes | Nats | Accuracy, 128 writes | Nats | Seconds per fit |
|---|---:|---:|---:|---:|---:|---:|
| Dense GDN | .03 | 70.25% | .5665 | 64.23% | .6606 | .92 |
| Geometric RoPE | .03 | 65.08% | .6224 | 59.26% | .6909 | 1.06 |
| Equal-energy phase | .01 | 50.97% | .6929 | 50.54% | .6931 | 1.13 |
| Fixed Fourier | .01 | 50.70% | .6931 | 50.46% | .6932 | 1.15 |
| Selective RoPE | .03 | 70.30% | .5664 | 64.22% | .6607 | 1.45 |
| Hybrid | .01 | 59.75% | .6638 | 56.65% | .6850 | 1.13 |
| Full-cache attention | .03 | 100% | .00027 | 100% | .00038 | .53 |

Equal-energy phase lost to dense by 19.28 percentage points (paired 95% t interval [−19.45, −19.12]), while hybrid beat phase by 8.78 points [8.63, 8.92]. All ten pairs agreed in each direction. Both two-sided exact sign-flip p-values were .00195. These prespecified tests assume conditional exchangeability of paired signs. They capture training-seed variation given the same test lists and tuning choices. They provide no domain or corpus uncertainty.

### Accuracy at specific lags

| Memory | 1 | 15 | 16 | 17 | 31 | 32 | 33 | 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Dense | .746 | .715 | .722 | .713 | .707 | .702 | .701 | .666 |
| Phase | .856 | .485 | .494 | .499 | .486 | .517 | .512 | .503 |
| Fixed | .808 | .482 | .494 | .503 | .489 | .521 | .507 | .511 |
| Hybrid | .626 | .619 | .629 | .604 | .612 | .617 | .595 | .576 |

Phase and fixed excel at lag 1, but are already near chance at 15 through 17. This table alone does not establish a special failure at exactly 16. The [controlled intervention](CLOCK.md) changes the wraparound sign and the separation between possible lags to test the mechanism more directly.

## Early task-aware response

At update 48 take an independent probe of 128 address lists. Since routing does not depend on signs, every read before the positive scale is **exactly** a linear form $Av$ conditional on the addresses. For a requested write $j$, the coefficient $A_j$ is its signed response. The normalized quantity $\rho=A_j/\|A\|_2$ is the population correlation of the read and target over random signs. For independent Gaussian values the sign-agreement probability would be $1/2+\arcsin(\rho)/\pi$. For binary signs, multiplying by the requested sign gives agreement probability
$$
 \Pr\left(\sum_{k\ne j} A_k\varepsilon_k < A_j\right)
 +\tfrac12\Pr\left(\sum_{k\ne j} A_k\varepsilon_k=A_j\right)
$$
with independent fair signs $\varepsilon_k$. The latter was estimated by 128 independent redraws per address list. The [numerical checks](check.py) also verify the identity by exhaustive enumeration on eight coordinates.

Each row below correlates an early score with final accuracy at 64 writes. Compute Spearman on means over all seeds at each arm and lag. The first column pools 384 delta architecture-lag means, followed by within-arm analyses of 64 lags. Attention is excluded because its state has a different budget. Retention and absolute mass use each aligned four-write group at its local end, before additional storage or reading. For that group let $M$ map its four values to the group-end state starting from zero. Absolute mass is $\|M\|_*$, the sum of its singular values. Relative retention divides this by $\sum_i\beta_i\prod_{j>i}a_j$ with both indices inside the group. All four lags in that group receive the same score. A dash denotes a constant score.

| Score | Pooled | Dense | RoPE | Phase | Fixed | Selective | Hybrid |
|---|---:|---:|---:|---:|---:|---:|---:|
| Negative lag | .215 | .976 | .966 | .024 | −.024 | .980 | .894 |
| Signed target coefficient | .928 | .976 | .966 | .173 | .052 | .980 | .923 |
| Signed normalized response | .925 | .976 | .966 | .342 | .111 | .980 | .923 |
| Gaussian transform | .925 | .976 | .966 | .347 | .112 | .980 | .923 |
| Binary redraws | .919 | .976 | .965 | .143 | .003 | .979 | .919 |
| Early probe accuracy | .905 | .925 | .934 | .021 | .018 | .927 | .846 |
| Absolute four-write nuclear sum | .901 | .282 | .137 | .073 | .048 | .229 | .331 |
| Relative four-write retention | −.719 | .178 | .296 | −.009 | — | .162 | .463 |

Relative retention can increase while the absolute response falls or moves off the relevant address. The score is .989 for phase and .966 for dense at step 48. The signed target coefficient already matches the more elaborate normalized diagnostic. Simple lag is equally informative within dense, ordinary RoPE and selective. Neither diagnostic gives high-quality lag predictions within phase or fixed. Pooled correlations largely reflect differences between arms, and lags are not independent replications. The exact computation of all target responses uses a triangular solve with quadratic storage. Scalar lag and early probe accuracy can be substantially cheaper.

## Reproduction

Use Python 3.12.7 and the pinned [requirements](requirements.txt) with PyTorch 2.11.0 on CPU. The original source docstring records a relative environment path used during development. Any matching virtual environment works. Three one-thread workers ran independently with common seeds per comparison. No external data or checkpoints. [Training](recall.py) and [analysis](report.py) scripts are local. Tests and paper tables can be reconstructed from [development](dev.jsonl) and [test](test.jsonl) without retraining. Running training again overwrites those records.

```sh
python -m pip install -r requirements.txt
python check.py
python recall.py dev
python recall.py test
python report.py
```

All 112 runs finished, 53,760 optimizer updates. The aggregate update loops took 40.73 seconds for 42 development runs and 73.66 seconds for 70 final runs. The [integrity checks](check.log) cover initial weight pairing, exact sequential and implicit transfer equality, gradient agreement, selective increment correctness, Gaussian and binary agreement identities and lack of duplicate address lists. A local [digest](lock.sha256) was taken before test training. It is an audit aid without an independent timestamp.
