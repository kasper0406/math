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
import GrowthBarrier
import GrowthDualSigns
import GrowthDualTail
import SmithCancel
import SmithFlagRepeatProduct
import GrowthGadgetSharp
import GrowthGadgetMM
import GrowthWeighted
import GrowthHeavy
import GrowthExceptions
import SmithPreparedProduct
import SmithUniformExample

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

/- Independent and common gauges, signed spectral tests, and mixed flags -/

#check GrowthGauge.lyapunov
/-- info: 'GrowthGauge.lyapunov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.lyapunov

#check GrowthGauge.shrink
/-- info: 'GrowthGauge.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.shrink

#check GrowthGauge.common_exact
/-- info: 'GrowthGauge.common_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.common_exact

#check GrowthGauge.common_lower
/-- info: 'GrowthGauge.common_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.common_lower

#check GrowthGauge.near
/-- info: 'GrowthGauge.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.near

#check GrowthGauge.separate
/-- info: 'GrowthGauge.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.separate

#check GrowthGauge.uniform_cost
/-- info: 'GrowthGauge.uniform_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.uniform_cost

#check GrowthGauge.individual
/-- info: 'GrowthGauge.individual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.individual

#check GrowthGauge.invariant
/-- info: 'GrowthGauge.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.invariant

#check GrowthGauge.uniform
/-- info: 'GrowthGauge.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.uniform

#check GrowthGauge.independent
/-- info: 'GrowthGauge.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGauge.independent

#check GrowthDecompose.trace_zero_sum
/-- info: 'GrowthDecompose.trace_zero_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDecompose.trace_zero_sum

#check GrowthDecompose.formula
/-- info: 'GrowthDecompose.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDecompose.formula

#check GrowthIrredundant.formula
/-- info: 'GrowthIrredundant.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthIrredundant.formula

#check GrowthPositive.formula
/-- info: 'GrowthPositive.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPositive.formula

#check GrowthDual.dual_exact
/-- info: 'GrowthDual.dual_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.dual_exact

#check GrowthDual.dual_exact_signed
/-- info: 'GrowthDual.dual_exact_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.dual_exact_signed

#check GrowthDual.discarded_exact
/-- info: 'GrowthDual.discarded_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.discarded_exact

#check GrowthDual.spectral_exact_signed
/-- info: 'GrowthDual.spectral_exact_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.spectral_exact_signed

#check GrowthDual.penalty_tail
/-- info: 'GrowthDual.penalty_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.penalty_tail

#check GrowthDual.Signs.exact_diagonal
/-- info: 'GrowthDual.Signs.exact_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Signs.exact_diagonal

#check GrowthDual.Signs.column_norm
/-- info: 'GrowthDual.Signs.column_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Signs.column_norm

#check GrowthDual.Signs.nonnegative
/-- info: 'GrowthDual.Signs.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Signs.nonnegative

#check GrowthDual.Signs.spike
/-- info: 'GrowthDual.Signs.spike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Signs.spike

#check GrowthDual.Signs.extension
/-- info: 'GrowthDual.Signs.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Signs.extension

#check SmithMixed.Flag.carries_iff
/-- info: 'SmithMixed.Flag.carries_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.carries_iff

#check SmithMixed.Flag.refine_iff
/-- info: 'SmithMixed.Flag.refine_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.refine_iff

#check SmithMixed.Flag.pair_iff
/-- info: 'SmithMixed.Flag.pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.pair_iff

#check SmithMixed.Flag.of_block_product
/-- info: 'SmithMixed.Flag.of_block_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.of_block_product

#check SmithMixed.Flag.simple_product
/-- info: 'SmithMixed.Flag.simple_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.simple_product

#check SmithMixed.Flag.profile_product
/-- info: 'SmithMixed.Flag.profile_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.profile_product

#check SmithMixed.Flag.limit_balance
/-- info: 'SmithMixed.Flag.limit_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.limit_balance

#check SmithMixed.Flag.rational_suffices
/-- info: 'SmithMixed.Flag.rational_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.rational_suffices

#check SmithMixed.Flag.rational_pair_suffices
/-- info: 'SmithMixed.Flag.rational_pair_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.rational_pair_suffices

#check SmithMixed.Flag.arbitrary_split
/-- info: 'SmithMixed.Flag.arbitrary_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.arbitrary_split

#check SmithMixed.Flag.arbitrary_order
/-- info: 'SmithMixed.Flag.arbitrary_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.arbitrary_order

#check SmithMixed.Flag.maximal_product
/-- info: 'SmithMixed.Flag.maximal_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.maximal_product

#check SmithMixed.Flag.reflects
/-- info: 'SmithMixed.Flag.reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.reflects

#check SmithMixed.Flag.maximal_iff
/-- info: 'SmithMixed.Flag.maximal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.maximal_iff

#check SmithMixed.Flag.copy_iff
/-- info: 'SmithMixed.Flag.copy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.copy_iff

#check SmithMixed.Flag.repeat_balance
/-- info: 'SmithMixed.Flag.repeat_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.repeat_balance

#check SmithMixed.Flag.of_passive_product
/-- info: 'SmithMixed.Flag.of_passive_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.of_passive_product

#check SmithMixed.Flag.uniform_copies
/-- info: 'SmithMixed.Flag.uniform_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.uniform_copies

#check SmithMixed.Flag.rational_of_uniform
/-- info: 'SmithMixed.Flag.rational_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.rational_of_uniform

#check SmithMixed.Flag.pair_of_uniform
/-- info: 'SmithMixed.Flag.pair_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.pair_of_uniform

#check SmithMixed.Flag.filtered_of_uniform
/-- info: 'SmithMixed.Flag.filtered_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.filtered_of_uniform

/- Shared leg separation and a growth bound -/

#check GrowthGadget.clipped
/-- info: 'GrowthGadget.clipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.clipped

#check GrowthGadget.aggregate
/-- info: 'GrowthGadget.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.aggregate

#check GrowthGadget.bound
/-- info: 'GrowthGadget.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.bound

#check GrowthGadget.literal
/-- info: 'GrowthGadget.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.literal

#check GrowthGadget.matched
/-- info: 'GrowthGadget.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.matched

#check GrowthGadget.full
/-- info: 'GrowthGadget.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.full

#check GrowthGadget.multiplication
/-- info: 'GrowthGadget.multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.multiplication

#check GrowthGadget.weighted
/-- info: 'GrowthGadget.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGadget.weighted

/- Spectral obstructions for exact multiplication -/

#check GrowthDual.low_intertwine
/-- info: 'GrowthDual.low_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.low_intertwine

#check GrowthDual.Padding.amplify
/-- info: 'GrowthDual.Padding.amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthDual.Padding.amplify

#check GrowthEmbed.spike_budget
/-- info: 'GrowthEmbed.spike_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEmbed.spike_budget

#check GrowthEmbed.obstruction
/-- info: 'GrowthEmbed.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEmbed.obstruction

#check GrowthEmbed.weighted
/-- info: 'GrowthEmbed.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEmbed.weighted

#check GrowthPrune.formula
/-- info: 'GrowthPrune.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPrune.formula

#check GrowthPrune.independent_spike
/-- info: 'GrowthPrune.independent_spike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPrune.independent_spike

#check GrowthHeavy.bound
/-- info: 'GrowthHeavy.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHeavy.bound

#check GrowthHeavy.independent_weighted
/-- info: 'GrowthHeavy.independent_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHeavy.independent_weighted

/- Optimal growth with a price per product -/

#check GrowthRepair.cut_square
/-- info: 'GrowthRepair.cut_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.cut_square

#check GrowthRepair.cut_save
/-- info: 'GrowthRepair.cut_save' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.cut_save

#check GrowthRepair.exact_repair
/-- info: 'GrowthRepair.exact_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.exact_repair

#check GrowthRepair.cost_repair
/-- info: 'GrowthRepair.cost_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.cost_repair

#check GrowthRepair.efficient_exists
/-- info: 'GrowthRepair.efficient_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.efficient_exists

#check GrowthRepair.rotate
/-- info: 'GrowthRepair.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.rotate

#check GrowthRepair.directional
/-- info: 'GrowthRepair.directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.directional

#check GrowthRepair.weight_cap
/-- info: 'GrowthRepair.weight_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.weight_cap

#check GrowthRepair.short_weight
/-- info: 'GrowthRepair.short_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.short_weight

#check GrowthRepair.exceptions
/-- info: 'GrowthRepair.exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.exceptions

#check GrowthRepair.sparse_penalty
/-- info: 'GrowthRepair.sparse_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.sparse_penalty

/- From residue tests to the full orbit -/

#check SmithGauge.factor_adapted
/-- info: 'SmithGauge.factor_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.factor_adapted

#check SmithGauge.balanced_vertex
/-- info: 'SmithGauge.balanced_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_vertex

#check SmithGauge.maximal_pair
/-- info: 'SmithGauge.maximal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.maximal_pair

#check SmithGauge.minor_mean
/-- info: 'SmithGauge.minor_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.minor_mean

#check SmithGauge.gibbs_support
/-- info: 'SmithGauge.gibbs_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.gibbs_support

#check SmithGauge.balanced_edge
/-- info: 'SmithGauge.balanced_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_edge

#check SmithGauge.certified_bound
/-- info: 'SmithGauge.certified_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_bound

#check SmithGauge.certified_inf
/-- info: 'SmithGauge.certified_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_inf

#check SmithGauge.necessary
/-- info: 'SmithGauge.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.necessary

#check SmithGauge.dense_of_divisible
/-- info: 'SmithGauge.dense_of_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.dense_of_divisible

#check SmithGauge.dense_of_algClosed
/-- info: 'SmithGauge.dense_of_algClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.dense_of_algClosed

#check SmithGauge.necessary_dense
/-- info: 'SmithGauge.necessary_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.necessary_dense

#check SmithGauge.certified_iff
/-- info: 'SmithGauge.certified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_iff

/- Preparation at arbitrary bases -/

#check SmithGauge.prepare
/-- info: 'SmithGauge.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.prepare

#check SmithGauge.prepared_exists
/-- info: 'SmithGauge.prepared_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.prepared_exists

#check SmithGauge.Prepared.iff
/-- info: 'SmithGauge.Prepared.iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Prepared.iff

#check SmithGauge.Prepared.value
/-- info: 'SmithGauge.Prepared.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Prepared.value

#check SmithGauge.Prepared.joined
/-- info: 'SmithGauge.Prepared.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Prepared.joined

#check SmithGauge.Prepared.add_iff
/-- info: 'SmithGauge.Prepared.add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Prepared.add_iff

/- Descent and mixed product criteria -/

#check SmithMixed.Flag.galois_iff
/-- info: 'SmithMixed.Flag.galois_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.galois_iff

#check SmithMixed.Flag.perfect_descent
/-- info: 'SmithMixed.Flag.perfect_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.perfect_descent

#check SmithMixed.Flag.Inseparable.failure
/-- info: 'SmithMixed.Flag.Inseparable.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Inseparable.failure

#check SmithMixed.Flag.Inseparable.necessary
/-- info: 'SmithMixed.Flag.Inseparable.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Inseparable.necessary

#check SmithGauge.balanced_join_uniform
/-- info: 'SmithGauge.balanced_join_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_uniform

#check SmithGauge.balanced_join_face
/-- info: 'SmithGauge.balanced_join_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_face

#check SmithGauge.balanced_join_exposed
/-- info: 'SmithGauge.balanced_join_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_exposed

#check SmithGauge.balanced_join_oblique
/-- info: 'SmithGauge.balanced_join_oblique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_oblique

#check SmithGauge.certified_add
/-- info: 'SmithGauge.certified_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add

#check SmithGauge.certified_add_oblique
/-- info: 'SmithGauge.certified_add_oblique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_oblique

#check SmithGauge.certified_add_perfect
/-- info: 'SmithGauge.certified_add_perfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_perfect
