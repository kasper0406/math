import GrowthCompact
import GrowthGap
import GrowthTranspose
import SmithGaugeExtension
import GrowthRobust
import GrowthProjection
import GrowthOverlap
import SmithProduct
import GrowthAlgorithm
import SmithRect
import SmithFilterTail

/-!
Verification entry points. Run `lake build` then `lake env lean Certificates.lean`.
The guarded reports fail on a changed axiom set. Check the printed signatures
to distinguish the unconditional results from the intermediate lemmas.
-/

/- Fixed-size matrix multiplication -/

#check GrowthExact.strict
/-- info: 'GrowthExact.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthExact.strict

#check GrowthExact.robust
/-- info: 'GrowthExact.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthExact.robust

/- Fixed network and field extension -/

#check SmithGauge.divisible_iff
/-- info: 'SmithGauge.divisible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.divisible_iff

#check SmithGauge.map_cost
/-- info: 'SmithGauge.map_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.map_cost

#check SmithGauge.infimum_le
/-- info: 'SmithGauge.infimum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.infimum_le

#check SmithGauge.local_certificate_descends
/-- info: 'SmithGauge.local_certificate_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.local_certificate_descends

/- Quantitative growth and coefficient error -/

#print GrowthQuantitative.Bound
#print GrowthQuantitative.Estimate
#print GrowthQuantitative.weight

#check GrowthQuantitative.quantitative
/-- info: 'GrowthQuantitative.quantitative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.quantitative

#check GrowthQuantitative.budget
/-- info: 'GrowthQuantitative.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.budget

#check GrowthQuantitative.penalty
/-- info: 'GrowthQuantitative.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.penalty

#check GrowthQuantitative.nineFourths
/-- info: 'GrowthQuantitative.nineFourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.nineFourths

#check GrowthQuantitative.approximate
/-- info: 'GrowthQuantitative.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.approximate

#check GrowthQuantitative.robust_penalty
/-- info: 'GrowthQuantitative.robust_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.robust_penalty

#check GrowthQuantitative.trace_penalty
/-- info: 'GrowthQuantitative.trace_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthQuantitative.trace_penalty

/- Finite stages, contracted networks and grouped products -/

#check SmithGauge.finite_range
/-- info: 'SmithGauge.finite_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.finite_range

#check SmithGauge.evaluate_gauge
/-- info: 'SmithGauge.evaluate_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.evaluate_gauge

#check SmithGauge.evaluate_le_cost
/-- info: 'SmithGauge.evaluate_le_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.evaluate_le_cost

#check SmithGauge.orbitInf_stages
/-- info: 'SmithGauge.orbitInf_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.orbitInf_stages

#check SmithGauge.orbitInf_tail
/-- info: 'SmithGauge.orbitInf_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.orbitInf_tail

#check SmithGauge.finite_optimal_move_iff
/-- info: 'SmithGauge.finite_optimal_move_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.finite_optimal_move_iff

#check SmithGauge.evaluate_join
/-- info: 'SmithGauge.evaluate_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.evaluate_join

#check SmithGauge.cost_join
/-- info: 'SmithGauge.cost_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.cost_join

#check SmithGauge.orbitInf_join_le
/-- info: 'SmithGauge.orbitInf_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.orbitInf_join_le

#check SmithGauge.finite_join_le
/-- info: 'SmithGauge.finite_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.finite_join_le

#check SmithGauge.product_iff_stars
/-- info: 'SmithGauge.product_iff_stars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.product_iff_stars

/- Ingredients for the stronger covariance estimate -/

#check GrowthAligned.approximants
/-- info: 'GrowthAligned.approximants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAligned.approximants

#check GrowthFrame.alignedFrames
/-- info: 'GrowthFrame.alignedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFrame.alignedFrames

#check GrowthFrame.proj_high
/-- info: 'GrowthFrame.proj_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFrame.proj_high

#check GrowthOverlap.rank_bound
/-- info: 'GrowthOverlap.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOverlap.rank_bound

#check GrowthOverlap.overlap
/-- info: 'GrowthOverlap.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOverlap.overlap

#check GrowthExact.contract
/-- info: 'GrowthExact.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthExact.contract

#check GrowthTranspose.weighted_bound
/-- info: 'GrowthTranspose.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTranspose.weighted_bound

#check GrowthTranspose.witness_compress
/-- info: 'GrowthTranspose.witness_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTranspose.witness_compress

#check GrowthGap.penalty
/-- info: 'GrowthGap.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGap.penalty

#check GrowthGap.nineFourths
/-- info: 'GrowthGap.nineFourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGap.nineFourths

/- Covariance bounds, rectangular costs and mixed flags -/

#check GrowthCyclic.simultaneous
/-- info: 'GrowthCyclic.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCyclic.simultaneous

#check GrowthAssembly.good
/-- info: 'GrowthAssembly.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAssembly.good

#check GrowthPenalty.alternative_complex
/-- info: 'GrowthPenalty.alternative_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.alternative_complex

#check GrowthPenalty.penalty_complex
/-- info: 'GrowthPenalty.penalty_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.penalty_complex

#check GrowthPenalty.nineFourths_complex
/-- info: 'GrowthPenalty.nineFourths_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.nineFourths_complex

#check GrowthPenalty.energy_complex
/-- info: 'GrowthPenalty.energy_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.energy_complex

#check GrowthPenalty.alternative_real
/-- info: 'GrowthPenalty.alternative_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.alternative_real

#check GrowthPenalty.penalty_real
/-- info: 'GrowthPenalty.penalty_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.penalty_real

#check GrowthPenalty.nineFourths_real
/-- info: 'GrowthPenalty.nineFourths_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.nineFourths_real

#check GrowthPenalty.energy_real
/-- info: 'GrowthPenalty.energy_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPenalty.energy_real

#check SmithIdeal.match_smith
/-- info: 'SmithIdeal.match_smith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.match_smith

#check SmithIdeal.minimal
/-- info: 'SmithIdeal.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.minimal

#check SmithIdeal.least_extension
/-- info: 'SmithIdeal.least_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.least_extension

#check SmithIdeal.contract
/-- info: 'SmithIdeal.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.contract

#check SmithIdeal.rect_sum
/-- info: 'SmithIdeal.rect_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.rect_sum

#check SmithIdeal.rect_product
/-- info: 'SmithIdeal.rect_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.rect_product

#check SmithMixed.mixed_flag_iff
/-- info: 'SmithMixed.mixed_flag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.mixed_flag_iff

#check SmithMixed.Rank.mixed_uniform
/-- info: 'SmithMixed.Rank.mixed_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Rank.mixed_uniform

#check SmithMixed.Rank.mixed_weighted
/-- info: 'SmithMixed.Rank.mixed_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Rank.mixed_weighted

/- Bilinear formulas as equations on all inputs -/

#check GrowthAlgorithm.computes_iff
/-- info: 'GrowthAlgorithm.computes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAlgorithm.computes_iff

#check GrowthAlgorithm.tradeoff_real
/-- info: 'GrowthAlgorithm.tradeoff_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAlgorithm.tradeoff_real

#check GrowthAlgorithm.tradeoff_complex
/-- info: 'GrowthAlgorithm.tradeoff_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAlgorithm.tradeoff_complex

#check GrowthAlgorithm.budget_real
/-- info: 'GrowthAlgorithm.budget_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAlgorithm.budget_real

#check GrowthAlgorithm.budget_complex
/-- info: 'GrowthAlgorithm.budget_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAlgorithm.budget_complex
