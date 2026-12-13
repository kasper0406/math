# Does phase help next-byte prediction?

[Plan](PLAN.md) · [Boundary check](EXTENSION.md) · [Independent seeds](REPEAT.md) · [Results](results.txt) · [All fits](runs.csv) · [Colab notebook](study-full.ipynb)

**The first comparison favored phase. The repeat did not establish a reliable advantage.** This is a short-training study on a familiar corpus. The large improvement on the [two-delay retrieval task](../retrieval/CLOCK.md) did not transfer to language modeling.

## Test loss in nats per byte

Each column averages eight paired training seeds on the same 512 test windows. Lower is better. Dashes indicate arms outside that stage.

| Model | Primary | Expanded grid | Fresh seeds |
|---|---:|---:|---:|
| Equal-energy phase | 1.610471 | 1.610471 | 1.611084 |
| Selective RoPE adaptation | 1.614933 | 1.618765 | 1.612956 |
| Dense Gated DeltaNet | 1.614681 | 1.618549 | — |
| Geometric RoPE | 1.612354 | 1.615725 | — |
| Fixed signed register | 1.614824 | 1.615540 | — |
| Ordinary RoPE attention | 1.802506 | 1.802506 | — |
| Cyclic | — | — | 1.612649 |
| Signed with 15 content phases | — | — | 1.611323 |
| Gated convolutional attention | — | — | 1.715981 |

* Primary phase minus selective was −.004462 [−.008335, −.000590], 6/8 wins, exact p = .03125. The secondary comparison with ordinary RoPE was inconclusive at −.001884 [−.006595, +.002828].
* The original development grid ended at .006, which won for all six arms. We added .009 and .012 for everyone before testing, retaining .006 as primary. The larger grid selected .009 for selective, dense, fixed and geometric and .006 for phase and attention. Phase minus selective became −.008294 [−.014073, −.002516]. The expanded comparison reuses seeds and runs. Selective at its original .006 did better on test.
* The supplementary repeat at .006 used eight new seeds. Phase minus selective was −.001872 [−.007329, +.003585], 5/8 wins, p = .484375. Cyclic minus phase was +.001565 [−.004090, +.007219]. The matched 15-phase signed control also had a slightly lower mean loss than cyclic.

Intervals are paired 95% t intervals, with two-sided exact sign flips assuming exchangeable signs. They describe initialization and training variation conditional on shared windows and rates. Only phase against selective is primary. Secondary comparisons have no multiplicity correction. Validation-selected rates can be noisy with two development seeds. These observations cannot establish an optimal learning rate.

## Predicting the effect of removing old values

In the final mixer only, zero out the value vectors before position 96 while freezing queries, keys, gates and the earlier layers. Let the removed read be r, the original read y, and the remaining map through normalization, gates, residuals, MLP and classifier be F. Predict the change in loss by evaluating cross-entropy at F(y) − DF(y)r and subtracting the original loss. The actual change uses F(y − r). The slope control linearizes the whole loss. This [diagnostic](diag.py) uses the known labels for the next 16 positions and double precision. It measures local sensitivity after training, with earlier routes to the past still available.

On phase models the median within-run Spearman correlation with the observed change over 64 validation windows was **.7688** for the projected logits, **.7641** for the loss slope, .2079 for the Frobenius norm of the transfer block, .1544 for removed magnitude and .0126 for relative nuclear retention of the last four writes. Mean absolute error was .01496 for logits versus .01629 for slope and .02298 for predicting zero. In 40.04% of the phase windows, removing the values **improved** the loss. Unsigned scores omit this information. The ordinary gradient is a strong baseline. The slight additional improvement does not show general superiority. The extended fixed arm had one effect below 1e-6 in magnitude. [All effects](final.json) and [per-arm summaries](results.txt) are included.

## Scope, fidelity and cost

These are three-layer models trained from scratch, width 128, four 32-dimensional heads, context 192, batch 16 and 512 AdamW updates each. We use 518,936 allocated parameters for the ordinary delta arms, 538,136 for selective and 461,696 for standard attention. The supplementary attention arm adds the matching causal convolution, head RMS normalization and output gate. Its decay and write rows are inactive. Fixed keys also leave projection weights inactive. All runs share the data schedule for each seed. We match examples and updates. Wall time, active weights and state budgets differ.

We adapt [Gated DeltaNet](https://arxiv.org/abs/2412.06464) and [Selective RoPE](https://arxiv.org/abs/2511.17388) to the same small stack. The latter follows the [published configuration](https://github.com/timurcarstensen/selective-rope/blob/d12e82503de1b5062870bd52ded9b4f364ce0ad3/configs/language_modeling/model/position_embedding/selective_rope.yaml) with normalized input, bias-free 128→32→64 projections, width-four causal depthwise filter, cumulative angles, base 500000 and split-half rotation. The [implementation](model.py) uses a local triangular solve, normalized keys and queries, sigmoid scalar gates, a shared output convention and no optimized upstream training kernels. See also [Muir](https://arxiv.org/abs/2611.08376), which changes readout and gate allocation at much larger scale. The study does not reproduce those papers' training budgets or establish a state-of-the-art result.

[WikiText-2 raw](https://huggingface.co/datasets/Salesforce/wikitext/tree/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1) uses the official splits. [Setup](setup_gpu.py) pins the revision and hashes of joined UTF-8 bytes. The earlier 48-byte pilots used this same corpus. Within each new evaluation split the windows are disjoint, but 9,517 of 98,304 test target positions and 2,578 of 49,152 validation targets were also used in those pilots. This is a fourfold increase in context on familiar data. There is no independent-corpus or long-document replication.

One Colab A100-SXM4 40 GB ran Python 3.13.18, PyTorch 2.14.1+cu130 and CUDA 13.0 with FP32 weights and TF32 allowed. The 60 development, 80 distinct final and 40 repeat fits finished with finite training logs. Altogether 92,160 updates and 283,115,520 byte targets counting repetitions, or 1,572,864 per fit. Summed timed portions took 466.14 seconds, including model and batch setup, graph capture, training and two intermediate probes. Final scoring, interventions, preflight and startup are excluded. This is neither end-to-end billing nor a kernel benchmark.

## Reproduce

From the parent directory, use Python 3.12 or later for the saved-data analysis. The notebook check additionally needs PyTorch, tested locally with 2.11.0.

```sh
shasum -c lm/lock.sha256
python lm/report.py
python lm/check_notebook.py
```

[Development](all_development.json), [final](final.json) and [repeat](repeat.json) records generate the printed summary and CSV. The [digest](lock.sha256) covers the plans and frozen programs, including an unused primary-only test bundle. It has no independent timestamp. The original study ran as staged Python programs on Colab. The [complete notebook](study-full.ipynb) packages them for a fresh CUDA runtime with torch and pyarrow. It runs the declared .006 primary, recomputes extended rates and runs the fixed-rate repeat. The final zip contains four JSON files. Use them with report.py in a fresh copy. Training may consume compute units. Release the runtime when done. Floating-point results may vary with hardware and libraries.

To regenerate the notebook, run `python lm/launch.py notebook` followed by `python lm/extension.py` in a copy. The assembly check compiles all cells, checks the loader, runs the CPU recurrence, gradient, clock and causality tests, and replays rate selection from stored records. It skips GPU training and downloads. The assembled notebook has not been rerun end to end on a second GPU.
