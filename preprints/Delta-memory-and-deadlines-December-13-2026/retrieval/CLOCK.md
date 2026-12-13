# When the sign of a recurrent clock matters

[Initial retrieval study](README.md) · [Frozen extension](CLOCK_PLAN.md) · [Replication plan](REPLICATION_PLAN.md) · [Exact loss comparison](CLOCK_PROOF.md) · [Implementation](clock_trial.py) · [Wide implementation](replicate.py)

**The effect depends on the distribution of requested delays.** With 64 binary writes and two possible lags, 16 and 32, switching from an antiperiodic to a periodic address rotation raised average learned accuracy from 50.31% to 74.19%. With lags 8 and 40, the gain was 1.16 percentage points and its interval included zero. The same interaction replicated with twice the state width and sequence length. Averaged uniformly over lags, the dense delta model was much stronger than either rotating model.

## Address clocks

Let $d$ be 16 or 32. Each write at time $t=0,\ldots,T-1$ uses key $U^tp(x_t)$, where $x_t$ is the address and $p$ maps it to a unit vector. The query for $x$ uses $U^Tq(x)$ with $q(x)$ a normalized learned projection. Before rotation the query has no lag information. All reads occur after the final write at the same time, with no decay or erasure in the read step. The input list consists of $T=4d$ different symbols drawn without replacement from 128. Each receives an independent random sign. The challenge is to output the sign associated with a requested symbol. No age, ordering information, answer sign or lag tag is supplied to the query. Training is separate per task. The read stage can learn the *distribution* of possible lags. This does not tell it which lag is requested. Outcomes concern learned routing for a structured input, without a language-model stack or a learned value encoder.

* **Phase** uses planar rotations of angles $(2j+1)\pi/d$ for $j=0,\ldots,d/2-1$. Each prekey plane is $\sqrt{2/d}(\cos\phi,\sin\phi)$ with learned phase $\phi=\tanh(2(u+v\,\mathrm{sigmoid}(u)))$. Here $u,v$ are that pair's coordinates after the linear projection and SiLU. Thus $U^d=-I$. **Fixed** sets every content angle to zero.
* **Cyclic** replaces the first plane by two real coordinates $1/\sqrt d$ and $1/\sqrt d$ with time multipliers $1$ and $(-1)^t$. Remaining planes use the same content map and rotations of angles $2\pi j/d$ for $j=1,\ldots,d/2-1$. Thus $U^d=I$. **Cycle0** sets every content angle to zero. The same linear rotation, including the alternating sign, acts on the unconstrained query coordinates.
* **Phase14** at $d=16$ fixes the first prekey angle to zero under the original signed clock. It controls for two inactive key-projection coordinates in cyclic. **Dense** uses learned normalized keys and queries with no time rotation.

For any fixed prekey, either rotating model has orthogonal consecutive copies for every window of length $d$. In complex coordinates the lag-$r$ autocorrelation is the mean of the $r$th powers of all roots of $z^d=-1$ or $z^d=1$, respectively. Both means vanish for $0<r<d$ by the geometric series. The two real coordinates in cyclic account for the roots $+1,-1$. Distinct content varies the phases, so this guarantee applies on every sequence for the two fixed-prekey controls only. Both fixed controls have the same maximum local retention. The change to an ordinary cyclic shift preserves full width, with determinant −1 at even width. The learned phase version has one fewer pair of angular features.

The intervention changes the frequency grid and introduces the constant and alternating coordinates. Changing the lag pair moves both endpoints. These experiments test a clock-by-task interaction and cannot isolate the wrap sign as its only cause. The clock identities are standard Fourier geometry. [RollPE](https://arxiv.org/abs/2511.11668) explicitly connects shifts to rotations. [RoFormer](https://arxiv.org/abs/2104.09864), [Selective RoPE](https://arxiv.org/abs/2511.17388), [Gated DeltaNet](https://arxiv.org/abs/2412.06464) and earlier work on [distributed delay lines](https://arxiv.org/abs/cond-mat/0402452) motivate the comparisons. The task and the measured intervention are the focus. This is not a priority claim for cyclic shifts, frequency grids or delta memory.

## Why these delays?

At separation $d$, the same content at one possible target time addresses the opposite direction at the other time under phase. Those contributions oppose one another when the model cannot tell the times apart and the task rewards either output equally. At separation $2d$ both systems use the same orientation for the two positions. A simple check is to ignore erasure and decay, and consider a pair of write slots separated by $d$. Swap the two symbols and negate their signs. The signed clock's additive memory state is unchanged, and the answer flips when it names either symbol. The uniform pair prior and random signs make this a measure-preserving pairing. Gates that depend on the input history, erasure and decay can defeat the symmetry. It is not a universal chance bound on the trained model.

The [separate proof](CLOCK_PROOF.md) treats constant gates and fixed prekeys with actual erasure. For the delay pair $d,2d$, both fixed clocks can reach 75% accuracy using the latest sign in the chosen residue alone. Yet the signed clock has minimum logistic loss $h(3/4)$, about .56234 nats, versus at most .48417 nats for the periodic clock. The proof does not cover learned symbol-dependent gates. Thus the learned accuracy gap can include an optimization effect. It cannot be read as a separation in maximum attainable accuracy.

## Design

The extension uses the original [optimizer, gates, probe scores and controls](PLAN.md). The common model has 48-wide address embeddings and LayerNorm, independent Q and K projections, scalar sigmoid decay and write gates initialized with biases 4.5 and −1, and a positive learned read multiplier. Addresses alone drive these projections. No value-dependent routing. We compute the model's linear transfer exactly by a triangular solve and backpropagate through it. There are 7,875 allocated parameters per arm at $d=16$ and 9,411 at $d=32$. Cyclic disables two raw key outputs or 96 weights. Fixed and cycle0 disable the entire key projection. The state representing the values has $d$ real scalars. A position counter would also be needed when streaming.

The first three tasks share mean lag 24. Train either on the single lag 24, the equal pair 16 and 32, or the equal pair 8 and 40. The fourth task uses all lags. In each list average the losses over the specified queries only. Every architecture sees the same list, initialization of common weights, and targets within a task and seed. Each job has 480 updates, 16 lists per update, warmup over 24 steps and cosine decay to 10% of peak, AdamW with norm clipping at one and weight decay .01. Each of six models and four tasks used two tuning seeds 601 and 602 with peaks .003, .01, .03. Choose mean validation loss minimum on 256 lists. Hold that choice fixed before training 10 fresh seeds 611 through 620 on a separate shared 2,048-list test set. Only training data are used for gradient updates. The winning peak for both learned clocks on both pair distributions was the upper endpoint .03. Other selected rates are in the [full results](clock_results.txt).

## Width 16 results

Entries are held-out percent accuracy. Here gap is the separation between possible lags. A row is a separately trained architecture under each task.

| Model | Lag 24 | Lags 16, 32 | Lags 8, 40 | Uniform 1–64 |
|---|---:|---:|---:|---:|
| Dense | 67.41 | 69.32 | 70.84 | 70.26 |
| Phase | 65.46 | 50.31 | 71.05 | 51.00 |
| Phase14 | 65.47 | 50.23 | 70.71 | 50.95 |
| Fixed | 63.56 | 50.01 | 69.84 | 50.87 |
| Cyclic | 64.99 | 74.19 | 72.21 | 54.24 |
| Cycle0 | 64.82 | 74.13 | 68.40 | 54.50 |

Against phase on the gap-$d$ task, cyclic improved by **23.88 percentage points** [23.37, 24.39]. The improvement on the gap-$2d$ task was 1.16 [−.66, 2.98]. The prespecified difference of these two gains was **22.72 points** [20.90, 24.54]. Both primary contrasts were positive in all ten pairs (two-sided exact sign-flip p = .00195 each at threshold .025). The result survived controlling for two inactive key coordinates with phase14. The fixed controls, which have identical perfect retention, differed by 24.12 points on the gap-$d$ task. Learned content phases were unnecessary for that gain.

The results do not imply uniform improvement. On the gap-$d$ task, cyclic reached 92.29% on lag 16 but just 56.09% on lag 32. Dense reached 72.59% and 66.04%, respectively. The average accuracy gain for cyclic comes with **worse older-item retrieval**. The test log loss on this task was .45314 nats for cyclic versus .69313 for phase and .57872 for dense. On gap $2d$, cyclic had worse log loss than phase (.58308 versus .56385) despite slightly better average accuracy. Dense won the uniform task by 16.02 points over cyclic.

At update 48 the mean signed target coefficient had descriptive Spearman correlation .963 with final accuracy across 24 architecture-task means, compared to .953 for the normalized coefficient, .934 for early accuracy, .926 for raw four-write nuclear sum, .375 for negative mean lag and −.501 for normalized retention. Within the four tasks the signed normalized response correlations were .543, .886, .257 and .943 respectively, over just six arms per task. The pooled correlation benefits from large differences between tasks and architectures. No inference treats them as independent.

## Width 32 replication

[Locked replication](REPLICATION_PLAN.md) · [Run table](wide_runs.csv) · [Summary](wide_results.txt)

Double width and length together, sample a random permutation of all 128 symbols and use lags {32,64} or {16,80}, both mean 48. Each architecture now trains with the frozen .03 peak. There is no separate development sweep here. Keep 480 steps, 16 lists per step, 8 paired seeds 711–718 and 1,024 new shared test lists. This tests a specific joint variation of length and width. It is not a new domain.

| Architecture | Lags 32, 64 accuracy | Nats | Lags 16, 80 accuracy | Nats |
|---|---:|---:|---:|---:|
| Dense | 62.64% | .63193 | 67.09% | .60736 |
| Phase | 50.72% | .69326 | 71.83% | .57379 |
| Cyclic | 74.55% | .45630 | 68.30% | .60380 |

The primary cyclic gain on gap $d$ was **23.83 points** [23.02, 24.64], and the difference of the gains between gap $d$ and gap $2d$ was **27.36 points** [19.64, 35.07]. Both were positive on all eight seeds (exact p = .00781 each). On gap $2d$ the mean cyclic difference was −3.53 points [−10.61, +3.55]. Seed 716 reached 50.00% for cyclic and 73.10% for phase. This comparison is inconclusive, and all seeds are retained. For gap $d$, cyclic again favored the nearer lag, reaching 90.77% at lag 32 and 58.33% at 64. Dense reached 64.54% and 60.74%.

All intervals in this note are 95% paired t intervals across training seeds conditional on fixed test samples and schedules. The exact two-sided sign-flip p-values use all sign assignments under exchangeability of paired signs. The two primary endpoints in each stage use a threshold of .025. Other contrasts are exploratory. The extension used 144 development and 240 evaluation fits. The replication used 48 evaluation fits. All completed without nonfinite gradient failures. Summed elapsed training-loop seconds over three concurrent CPU workers were 150.94, 273.91 and 134.32 respectively. They exclude data preparation, evaluation and diagnostics. All three studies including the [original](README.md) total 544 jobs, 261,120 updates, 4,177,920 training list presentations and approximately 674 summed training-loop seconds.

## Reproduction

Run inside this directory, in the [environment](requirements.txt) described in the [original study](README.md). Run each training script in a fresh copy since it overwrites its output. The report scripts read only the standard library and local JSONL files. Data are deterministic synthetic samples and require no network after package installation.

```sh
python check_loss.py
python clock_trial.py check
python clock_trial.py dev
python clock_trial.py test
python clock_report.py
python replicate.py
python wide_report.py
```

[Clock development](clock_dev.jsonl) · [Clock test](clock_test.jsonl) · [Per-run results](clock_runs.csv) · [Task means](clock_means.csv) · [Replication test](wide.jsonl) · [Clock checks](clock_check.log) · [Replication log and checks](wide.log) · [Proof checks](loss_check.txt)

The [clock digest](clock_lock.sha256) and [replication digest](replication_lock.sha256) document the code and design at launch. They are local aids without trusted timestamps. The replication check verifies that all 251,648 distinct sampled address lists have different first 64 entries across studies and splits, counting each shared input list once. Within-seed reuse across models, tasks and learning rates is intentional. The synthetic programs assess this particular task. They do not model general language learning or match the throughput of optimized kernels.
