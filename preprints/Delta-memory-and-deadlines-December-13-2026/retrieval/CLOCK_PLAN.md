# Clock intervention after the original retrieval result

13 December 2026. Locked before running or tuning this extension. The ordinary phase model scored near chance in the first retrieval experiment. Its d-dimensional clock sends a repeated projected key to its negative after d steps. For uniform pairing at two lags separated by d, this causes cancellation in the additive, no-decay limit. We test an exact alternative time evolution that preserves the d-step repeated-content guarantee but changes the wrap sign. This is a new empirical comparison in this project. Cyclic shifts and Fourier parameterizations have prior art.

## Training and test populations

Keep the original PLAN.md setup and all 64 writes including distractors. Queries have no lag feature. Train and score four task distributions separately. The required lags are {24}, {16,32}, {8,40} or {1,…,64}, uniform over the chosen set. All first three tasks have mean lag 24. The gap between the two possible lags is 16 or 32. The all-lag task provides an independent replication of the prior challenge. For the one- and two-lag tasks train and score on exactly these counterfactual queries per sequence, with the same writes and updates as before. There are fewer scored labels than in the all-lag task. Paired sequence and label streams match across tasks.

## Models

Use d=16. Controls are dense, original phase, original fixed Fourier, and phase with content in the first rotation plane suppressed (phase14). The two intervention arms replace the first pair with two weight 1/4 coordinates, one constant and one multiplied by (−1)^t. The remaining seven rotation angles are 2πj/16 for j=1 through 7 with weight √(2/16) per pair. Queries use the same positions and normalized raw coordinates. In cyclic the seven pairs carry the same bounded content phases as in phase14. In cycle0 all are fixed. These real coordinates give the spectrum of an ordinary cyclic shift. No read compensation side information, new weights or state dimensions. The first pair's key parameters in cyclic and phase14 are inactive.

## Budgets and endpoints

Use the original per-variant development search, now per task, with fresh seeds 601 and 602, the same peaks .003, .01, .03, and 256 validation sequences. Test 10 paired seeds 611–620 on 2,048 new held-out sequences. Record nonfinite failures and omit inferential tests if any occur. Preserve all 64 response rows for analysis. Score the same update-48 diagnostics as before on 128 new probe sequences. Assess prediction via Spearman across 24 task-architecture means. Record the margin on one- versus two-lag tasks to see how interference varies. Check against all earlier training and evaluation inputs for exact duplicate sequences.

The first primary contrast is the paired accuracy advantage of cyclic over phase on the gap-16 task. The second is the gap-16 advantage minus the same advantage on the gap-32 task. We predict both positive. Use exact two-sided sign flips of the 10 paired seed contrasts under conditional exchangeability at .025 per comparison. Present 95% paired t intervals and report every result, including unfavorable effects on the all-lag and fixed tasks. All other contrasts are descriptive. A gain against phase on this targeted comparison would not imply better general retrieval than dense or attention, nor a better language model.
