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
import GrowthRestricted
import GrowthRaw
import GrowthSharedSigns
import GrowthSharedTrade
import GrowthSharedBlock
import GrowthSharedRank
import SmithFullStages
import GrowthPowerTest
import GrowthCrossProtected
import GrowthCrossPower
import SmithFullRange
import SmithTensorNetwork
import SmithFullProduct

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

/- One-wire projections -/

#check GrowthSpread.signed_clip
/-- info: 'GrowthSpread.signed_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpread.signed_clip

#check GrowthSpread.oblique
/-- info: 'GrowthSpread.oblique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpread.oblique

/- Rank sums and cancellation -/

#check GrowthTurn.resolution
/-- info: 'GrowthTurn.resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.resolution

#check GrowthTurn.signed
/-- info: 'GrowthTurn.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.signed

#check GrowthTurn.spread
/-- info: 'GrowthTurn.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.spread

#check GrowthTurn.expansion
/-- info: 'GrowthTurn.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.expansion

#check GrowthTurn.tail_charge
/-- info: 'GrowthTurn.tail_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.tail_charge

#check GrowthTurn.tail_nuclear
/-- info: 'GrowthTurn.tail_nuclear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.tail_nuclear

#check GrowthTurn.spectral_spread_sharp
/-- info: 'GrowthTurn.spectral_spread_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.spectral_spread_sharp

#check GrowthTurn.count
/-- info: 'GrowthTurn.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.count

#check GrowthTurn.score_bound
/-- info: 'GrowthTurn.score_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.score_bound

#check GrowthTurn.trace_excess
/-- info: 'GrowthTurn.trace_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.trace_excess

#check GrowthTurn.saturated
/-- info: 'GrowthTurn.saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.saturated

#check GrowthTurn.surplus
/-- info: 'GrowthTurn.surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.surplus

#check GrowthTurn.mixed
/-- info: 'GrowthTurn.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.mixed

#check GrowthTurn.efficient_surplus
/-- info: 'GrowthTurn.efficient_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.efficient_surplus

#check GrowthTurn.gain_cost
/-- info: 'GrowthTurn.gain_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.gain_cost

#check GrowthTurn.gain_diag
/-- info: 'GrowthTurn.gain_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.gain_diag

#check GrowthTurn.gain_square
/-- info: 'GrowthTurn.gain_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.gain_square

#check GrowthTurn.cycle_energy
/-- info: 'GrowthTurn.cycle_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.cycle_energy

#check GrowthTurn.switch
/-- info: 'GrowthTurn.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.switch

#check GrowthTurn.cross_total
/-- info: 'GrowthTurn.cross_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.cross_total

#check GrowthTurn.signed_tradeoff
/-- info: 'GrowthTurn.signed_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.signed_tradeoff

#check GrowthTurn.signed_penalty
/-- info: 'GrowthTurn.signed_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.signed_penalty

#check GrowthTurn.saturated_budget
/-- info: 'GrowthTurn.saturated_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.saturated_budget

#check GrowthTurn.signed_budget
/-- info: 'GrowthTurn.signed_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.signed_budget

#check GrowthTurn.surplus_alternative
/-- info: 'GrowthTurn.surplus_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.surplus_alternative

/- Concentration at a joint price -/

#check GrowthRepair.shift_exact
/-- info: 'GrowthRepair.shift_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.shift_exact

#check GrowthRepair.shift_price
/-- info: 'GrowthRepair.shift_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.shift_price

#check GrowthRepair.shift_save
/-- info: 'GrowthRepair.shift_save' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.shift_save

#check GrowthRepair.shift_quadratic
/-- info: 'GrowthRepair.shift_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.shift_quadratic

#check GrowthRepair.column_bound
/-- info: 'GrowthRepair.column_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.column_bound

#check GrowthRepair.column_total
/-- info: 'GrowthRepair.column_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.column_total

#check GrowthRepair.frame_cap
/-- info: 'GrowthRepair.frame_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.frame_cap

#check GrowthRepair.weight_energy
/-- info: 'GrowthRepair.weight_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.weight_energy

#check GrowthRepair.removed
/-- info: 'GrowthRepair.removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.removed

#check GrowthRepair.response_energy
/-- info: 'GrowthRepair.response_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.response_energy

#check GrowthRepair.score_energy
/-- info: 'GrowthRepair.score_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.score_energy

#check GrowthRepair.score_total
/-- info: 'GrowthRepair.score_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.score_total

#check GrowthRepair.raw_penalty
/-- info: 'GrowthRepair.raw_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRepair.raw_penalty

/- Recomposition before substitution -/

#check GrowthShared.count
/-- info: 'GrowthShared.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.count

#check GrowthShared.value_rebuild
/-- info: 'GrowthShared.value_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.value_rebuild

#check GrowthShared.growth_rebuild
/-- info: 'GrowthShared.growth_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.growth_rebuild

#check GrowthShared.realizes
/-- info: 'GrowthShared.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.realizes

#check GrowthShared.sections
/-- info: 'GrowthShared.sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.sections

#check GrowthShared.universal
/-- info: 'GrowthShared.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.universal

#check GrowthShared.matched_lower
/-- info: 'GrowthShared.matched_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.matched_lower

#check GrowthShared.rank_plan
/-- info: 'GrowthShared.rank_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.rank_plan

#check GrowthShared.balanced
/-- info: 'GrowthShared.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.balanced

#check GrowthShared.robust
/-- info: 'GrowthShared.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.robust

#check GrowthShared.batch_count
/-- info: 'GrowthShared.batch_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.batch_count

#check GrowthShared.batch_value
/-- info: 'GrowthShared.batch_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.batch_value

#check GrowthShared.batch_post
/-- info: 'GrowthShared.batch_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.batch_post

#check GrowthShared.batch_pre
/-- info: 'GrowthShared.batch_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.batch_pre

#check GrowthShared.signed_plan
/-- info: 'GrowthShared.signed_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.signed_plan

/- The valued ultralimit field -/

#check SmithGauge.Ultra.isometry
/-- info: 'SmithGauge.Ultra.isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.isometry

#check SmithGauge.Ultra.gauge_surjective
/-- info: 'SmithGauge.Ultra.gauge_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.gauge_surjective

#check SmithGauge.Ultra.assemble
/-- info: 'SmithGauge.Ultra.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.assemble

#check SmithGauge.Ultra.closed
/-- info: 'SmithGauge.Ultra.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.closed

#check SmithGauge.Ultra.residue_ext_closed
/-- info: 'SmithGauge.Ultra.residue_ext_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.residue_ext_closed

#check SmithGauge.Ultra.power_limit
/-- info: 'SmithGauge.Ultra.power_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.power_limit

#check SmithGauge.Ultra.vertex_limit
/-- info: 'SmithGauge.Ultra.vertex_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.vertex_limit

#check SmithGauge.Ultra.pair_limit
/-- info: 'SmithGauge.Ultra.pair_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.pair_limit

#check SmithGauge.Ultra.cost_limit
/-- info: 'SmithGauge.Ultra.cost_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.cost_limit

#check SmithGauge.Ultra.range_closure
/-- info: 'SmithGauge.Ultra.range_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.range_closure

#check SmithGauge.Ultra.inf_eq_of_contraction
/-- info: 'SmithGauge.Ultra.inf_eq_of_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.inf_eq_of_contraction

#check SmithGauge.Ultra.realize
/-- info: 'SmithGauge.Ultra.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.realize

#check SmithGauge.Ultra.attain
/-- info: 'SmithGauge.Ultra.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.attain

#check SmithGauge.Ultra.scaled_cost
/-- info: 'SmithGauge.Ultra.scaled_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.scaled_cost

#check SmithGauge.Ultra.all_lengths
/-- info: 'SmithGauge.Ultra.all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.all_lengths

#check SmithGauge.Ultra.all_lengths_of_closed
/-- info: 'SmithGauge.Ultra.all_lengths_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.all_lengths_of_closed

#check SmithGauge.Ultra.attain_scaled
/-- info: 'SmithGauge.Ultra.attain_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.attain_scaled

#check SmithGauge.Ultra.optimal_certified
/-- info: 'SmithGauge.Ultra.optimal_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.optimal_certified

#check SmithGauge.Ultra.add_iff
/-- info: 'SmithGauge.Ultra.add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Ultra.add_iff

/- Attainment from full cut minors -/

#check SmithGauge.probe_move
/-- info: 'SmithGauge.probe_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.probe_move

#check SmithGauge.probe_bound
/-- info: 'SmithGauge.probe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.probe_bound

#check SmithGauge.Detects.control
/-- info: 'SmithGauge.Detects.control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Detects.control

#check SmithGauge.normalize_gauge
/-- info: 'SmithGauge.normalize_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.normalize_gauge

#check SmithGauge.Detects.bounded
/-- info: 'SmithGauge.Detects.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Detects.bounded

#check SmithGauge.Detects.attain
/-- info: 'SmithGauge.Detects.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Detects.attain

#check SmithGauge.cut_factor
/-- info: 'SmithGauge.cut_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.cut_factor

#check SmithGauge.FullCuts.invertible
/-- info: 'SmithGauge.FullCuts.invertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.invertible

#check SmithGauge.FullCuts.detects
/-- info: 'SmithGauge.FullCuts.detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.detects

#check SmithGauge.FullCuts.attain
/-- info: 'SmithGauge.FullCuts.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.attain

#check SmithGauge.FullCuts.optimal
/-- info: 'SmithGauge.FullCuts.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.optimal

#check SmithGauge.FullCuts.add_iff
/-- info: 'SmithGauge.FullCuts.add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.add_iff

#check SmithGauge.FullCuts.map
/-- info: 'SmithGauge.FullCuts.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.map

#check SmithGauge.FullCuts.stages_iff
/-- info: 'SmithGauge.FullCuts.stages_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.stages_iff

/- Signed components and arbitrary input recomposition -/

#check GrowthTurn.signed_spectral
/-- info: 'GrowthTurn.signed_spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTurn.signed_spectral

#check GrowthShared.of_gram
/-- info: 'GrowthShared.of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.of_gram

#check GrowthShared.sector_trade
/-- info: 'GrowthShared.sector_trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.sector_trade

#check GrowthShared.arbitrary
/-- info: 'GrowthShared.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthShared.arbitrary

#check GrowthEigen.peel
/-- info: 'GrowthEigen.peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.peel

#check GrowthEigen.spectral
/-- info: 'GrowthEigen.spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.spectral

#check GrowthEigen.trace_estimate
/-- info: 'GrowthEigen.trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.trace_estimate

#check GrowthEigen.trace_power
/-- info: 'GrowthEigen.trace_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.trace_power

#check GrowthEigen.crossing_tradeoff
/-- info: 'GrowthEigen.crossing_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.crossing_tradeoff

#check GrowthEigen.signed_tradeoff
/-- info: 'GrowthEigen.signed_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.signed_tradeoff

#check GrowthEigen.tradeoff
/-- info: 'GrowthEigen.tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.tradeoff

#check GrowthEigen.real_spectrum
/-- info: 'GrowthEigen.real_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.real_spectrum

#check GrowthEigen.penalty
/-- info: 'GrowthEigen.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.penalty

#check GrowthEigen.row_energy
/-- info: 'GrowthEigen.row_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.row_energy

#check GrowthEigen.capped
/-- info: 'GrowthEigen.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.capped

#check GrowthEigen.selection
/-- info: 'GrowthEigen.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.selection

#check GrowthEigen.subset
/-- info: 'GrowthEigen.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.subset

#check GrowthEigen.cheap_subset
/-- info: 'GrowthEigen.cheap_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.cheap_subset

#check GrowthEigen.localized
/-- info: 'GrowthEigen.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.localized

#check GrowthEigen.fejer_bound
/-- info: 'GrowthEigen.fejer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.fejer_bound

#check GrowthEigen.boundary_moment
/-- info: 'GrowthEigen.boundary_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.boundary_moment

#check GrowthEigen.moment_radius
/-- info: 'GrowthEigen.moment_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.moment_radius

#check GrowthEigen.moment_lift
/-- info: 'GrowthEigen.moment_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.moment_lift

#check GrowthEigen.PowerTest.radius
/-- info: 'GrowthEigen.PowerTest.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.PowerTest.radius

#check GrowthEigen.PowerTest.energy_bound
/-- info: 'GrowthEigen.PowerTest.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.PowerTest.energy_bound

#check GrowthEigen.power_penalty
/-- info: 'GrowthEigen.power_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.power_penalty

#check GrowthEigen.joint_weight
/-- info: 'GrowthEigen.joint_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.joint_weight

#check GrowthEigen.outlier_tests
/-- info: 'GrowthEigen.outlier_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.outlier_tests

#check GrowthEigen.outlier_weight
/-- info: 'GrowthEigen.outlier_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.outlier_weight

#check GrowthEigen.outlier_count
/-- info: 'GrowthEigen.outlier_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthEigen.outlier_count

#check GrowthCross.pair_trace
/-- info: 'GrowthCross.pair_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.pair_trace

#check GrowthCross.cancellation_common
/-- info: 'GrowthCross.cancellation_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.cancellation_common

#check GrowthCross.cancellation_limit
/-- info: 'GrowthCross.cancellation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.cancellation_limit

#check GrowthCross.replacement
/-- info: 'GrowthCross.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.replacement

#check GrowthCross.independent
/-- info: 'GrowthCross.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.independent

#check GrowthCross.Example.strassen
/-- info: 'GrowthCross.Example.strassen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.strassen

#check GrowthCross.Example.exact_rule
/-- info: 'GrowthCross.Example.exact_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.exact_rule

#check GrowthCross.Example.simple
/-- info: 'GrowthCross.Example.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.simple

#check GrowthCross.Example.independent_rule
/-- info: 'GrowthCross.Example.independent_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.independent_rule

#check GrowthCross.Example.hostile
/-- info: 'GrowthCross.Example.hostile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.hostile

#check GrowthCross.Extension.extend
/-- info: 'GrowthCross.Extension.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Extension.extend

#check GrowthCross.Extension.protected_terms
/-- info: 'GrowthCross.Extension.protected_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Extension.protected_terms

#check GrowthCross.Extension.retained
/-- info: 'GrowthCross.Extension.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Extension.retained

#check SmithGauge.panel_factor
/-- info: 'SmithGauge.panel_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.panel_factor

#check SmithGauge.FullCuts.le
/-- info: 'SmithGauge.FullCuts.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.le

#check SmithGauge.panel_reconstruct
/-- info: 'SmithGauge.panel_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.panel_reconstruct

#check SmithGauge.FullCuts.align
/-- info: 'SmithGauge.FullCuts.align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.align

#check SmithGauge.Aligned.all
/-- info: 'SmithGauge.Aligned.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Aligned.all

#check SmithGauge.FullCuts.responses
/-- info: 'SmithGauge.FullCuts.responses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.responses

#check SmithGauge.evaluate_pin
/-- info: 'SmithGauge.evaluate_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.evaluate_pin

#check SmithGauge.product_of_responses
/-- info: 'SmithGauge.product_of_responses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.product_of_responses

#check SmithGauge.FullCuts.unique
/-- info: 'SmithGauge.FullCuts.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.unique

#check SmithGauge.cost_scalars
/-- info: 'SmithGauge.cost_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.cost_scalars

#check SmithGauge.FullCuts.costs
/-- info: 'SmithGauge.FullCuts.costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.costs

#check SmithGauge.FullCuts.intrinsic
/-- info: 'SmithGauge.FullCuts.intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.intrinsic

#check SmithGauge.FullCuts.extension_costs
/-- info: 'SmithGauge.FullCuts.extension_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.extension_costs

#check SmithGauge.FullCuts.intrinsic_stages
/-- info: 'SmithGauge.FullCuts.intrinsic_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.intrinsic_stages

#check SmithGauge.widths_pos
/-- info: 'SmithGauge.widths_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.widths_pos

#check SmithGauge.FullCuts.full_range
/-- info: 'SmithGauge.FullCuts.full_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.full_range

#check SmithGauge.FullCuts.full_minimum
/-- info: 'SmithGauge.FullCuts.full_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.full_minimum

#check SmithGauge.balanced_join_detection
/-- info: 'SmithGauge.balanced_join_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_detection

#check SmithGauge.detection_test
/-- info: 'SmithGauge.detection_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.detection_test

#check SmithGauge.certified_add_detection
/-- info: 'SmithGauge.certified_add_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_detection

#check SmithMixed.Flag.Joint.simultaneous_mean
/-- info: 'SmithMixed.Flag.Joint.simultaneous_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.simultaneous_mean

#check SmithMixed.Flag.Joint.common_split
/-- info: 'SmithMixed.Flag.Joint.common_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.common_split

#check SmithMixed.Flag.Joint.same_split
/-- info: 'SmithMixed.Flag.Joint.same_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.same_split

#check SmithMixed.Flag.Joint.minimum
/-- info: 'SmithMixed.Flag.Joint.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.minimum

#check SmithMixed.Flag.Joint.Minimal.agree
/-- info: 'SmithMixed.Flag.Joint.Minimal.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Minimal.agree

#check SmithMixed.Flag.Joint.canonical
/-- info: 'SmithMixed.Flag.Joint.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.canonical

#check SmithMixed.Flag.Joint.violation
/-- info: 'SmithMixed.Flag.Joint.violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.violation

#check SmithMixed.Flag.Joint.tensor_act
/-- info: 'SmithMixed.Flag.Joint.tensor_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.tensor_act

#check SmithMixed.Flag.Joint.cheap_powers
/-- info: 'SmithMixed.Flag.Joint.cheap_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.cheap_powers

#check SmithMixed.Flag.Joint.Witness.lower
/-- info: 'SmithMixed.Flag.Joint.Witness.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Witness.lower

#check SmithMixed.Flag.Joint.Witness.pair
/-- info: 'SmithMixed.Flag.Joint.Witness.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Witness.pair

#check SmithMixed.Flag.Joint.admissible_shuffle
/-- info: 'SmithMixed.Flag.Joint.admissible_shuffle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.admissible_shuffle

#check SmithMixed.Flag.Joint.pairing_pair
/-- info: 'SmithMixed.Flag.Joint.pairing_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.pairing_pair

#check SmithMixed.Flag.Joint.pairing_change
/-- info: 'SmithMixed.Flag.Joint.pairing_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.pairing_change

#check SmithMixed.Flag.Joint.obstruction
/-- info: 'SmithMixed.Flag.Joint.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.obstruction

#check SmithMixed.Flag.Joint.Detection.product
/-- info: 'SmithMixed.Flag.Joint.Detection.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Detection.product

#check SmithMixed.Flag.Joint.empty_product
/-- info: 'SmithMixed.Flag.Joint.empty_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.empty_product

#check SmithMixed.Flag.Joint.joint_limit
/-- info: 'SmithMixed.Flag.Joint.joint_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.joint_limit

#check SmithMixed.Flag.Joint.RationalDetection.product
/-- info: 'SmithMixed.Flag.Joint.RationalDetection.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalDetection.product

#check SmithMixed.Flag.Joint.alternant_killed
/-- info: 'SmithMixed.Flag.Joint.alternant_killed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.alternant_killed

#check SmithMixed.Flag.Joint.LeadingWords.coefficients
/-- info: 'SmithMixed.Flag.Joint.LeadingWords.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.LeadingWords.coefficients

#check SmithMixed.Flag.Joint.LeadingWords.witness
/-- info: 'SmithMixed.Flag.Joint.LeadingWords.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.LeadingWords.witness

#check SmithMixed.Flag.Joint.SignedDetection.detection
/-- info: 'SmithMixed.Flag.Joint.SignedDetection.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.SignedDetection.detection

#check SmithMixed.Flag.Joint.RationalAlternants.detection
/-- info: 'SmithMixed.Flag.Joint.RationalAlternants.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalAlternants.detection

#check SmithMixed.Flag.Joint.Minimal.normalized
/-- info: 'SmithMixed.Flag.Joint.Minimal.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Minimal.normalized

#check SmithMixed.Flag.Joint.Minimal.fixed
/-- info: 'SmithMixed.Flag.Joint.Minimal.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Minimal.fixed

#check SmithMixed.Flag.Joint.Balanced.lower
/-- info: 'SmithMixed.Flag.Joint.Balanced.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Balanced.lower

#check SmithMixed.Flag.Joint.galois
/-- info: 'SmithMixed.Flag.Joint.galois' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.galois

#check SmithMixed.Flag.Joint.perfect_product
/-- info: 'SmithMixed.Flag.Joint.perfect_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.perfect_product

#check SmithGauge.CommonCuts.full
/-- info: 'SmithGauge.CommonCuts.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.CommonCuts.full

#check SmithGauge.CommonCuts.full_add_detection
/-- info: 'SmithGauge.CommonCuts.full_add_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.CommonCuts.full_add_detection

#check SmithGauge.FullCuts.stages_add_detection
/-- info: 'SmithGauge.FullCuts.stages_add_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.stages_add_detection

#check GrowthCross.Example.second_large
/-- info: 'GrowthCross.Example.second_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.second_large

#check GrowthCross.Example.second_detects
/-- info: 'GrowthCross.Example.second_detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Example.second_detects
