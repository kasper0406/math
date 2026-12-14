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
import SmithTreeColumns
import SmithWordOrbit
import GrowthSpreadNextCommon
import GrowthRouteDirect
import GrowthHollowLift
import GrowthRouteMixed
import GrowthFrontBudget
import GrowthInternalBudget
import GrowthLocalSpread
import SmithAdelicDiagonal
import SmithSupportField
import SmithWitnessTree
import GrowthFoldExponent
import GrowthChainSelect
import GrowthChainWeight
import GrowthBatchLaw
import SmithLiftCriterion
import SmithPivotFlagOptimal
import SmithReductionAlmost
import GrowthCrossMass
import GrowthCrossSelect
import GrowthFusionBalance
import GrowthFusionOpenAI
import GrowthSpillFamily
import SmithBridgeResponse
import SmithBridgeSlope
import GrowthSpillMany
import SmithBridgeForestSlope
import GrowthChordFamily
import GrowthCircuit
import GrowthVolumeFamily
import SmithHahnStar
import SmithOverlapSlope
import GrowthLensMatching
import GrowthPartnerFamily
import GrowthSeedRobust
import SmithRootPair
import SmithWeakCommon
import SmithRootHahn
import GrowthFractionRect
import GrowthAnchorMoment
import GrowthJointResolve
import GrowthMaskSparse
import SmithDescentResidue
import SmithSquarePrice
import GrowthFilterPad
import GrowthFilterTail
import GrowthPulseAggregate
import GrowthTransferCover
import GrowthTransferFilter
import GrowthTripleObstruction
import SmithBranchRegular
import GrowthSaturationEnds
import GrowthTransferLarge
import GrowthChannelShared
import GrowthFusionLatin
import GrowthVolumeReal
import SmithBiasTree
import GrowthLatinSize
import GrowthConditionalGain
import GrowthConditionalLatin
import GrowthPackingSharedDense
import GrowthCrossWalshParity
import GrowthGridReal
import SmithWidePolygon
import SmithSkewTree
import GrowthBasisApprox
import GrowthOrbitRetention
import SmithInsideRank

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

#check SmithIdeal.split_inverse
/-- info: 'SmithIdeal.split_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.split_inverse

#check SmithIdeal.trim
/-- info: 'SmithIdeal.trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.trim

#check SmithIdeal.rank_panel
/-- info: 'SmithIdeal.rank_panel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithIdeal.rank_panel

#check SmithGauge.reduce_bonds
/-- info: 'SmithGauge.reduce_bonds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.reduce_bonds

#check SmithGauge.evaluate_squeeze
/-- info: 'SmithGauge.evaluate_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.evaluate_squeeze

#check SmithGauge.squeeze_cost
/-- info: 'SmithGauge.squeeze_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.squeeze_cost

#check SmithGauge.compress
/-- info: 'SmithGauge.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.compress

#check SmithGauge.coinitial_full
/-- info: 'SmithGauge.coinitial_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.coinitial_full

#check SmithGauge.all_eq_full
/-- info: 'SmithGauge.all_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.all_eq_full

#check SmithGauge.FullCuts.all_inf
/-- info: 'SmithGauge.FullCuts.all_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.all_inf

#check SmithGauge.FullCuts.all_minimum
/-- info: 'SmithGauge.FullCuts.all_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.all_minimum

#check SmithGauge.TreeIncidence.unique
/-- info: 'SmithGauge.TreeIncidence.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.unique

#check SmithGauge.TreeIncidence.realize
/-- info: 'SmithGauge.TreeIncidence.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.realize

#check SmithGauge.TreeIncidence.minimal
/-- info: 'SmithGauge.TreeIncidence.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.minimal

#check SmithGauge.TreeIncidence.realize_inf
/-- info: 'SmithGauge.TreeIncidence.realize_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.realize_inf

#check SmithGauge.TreeIncidence.lower
/-- info: 'SmithGauge.TreeIncidence.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.lower

#check SmithGauge.TreeIncidence.attain
/-- info: 'SmithGauge.TreeIncidence.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.attain

#check SmithGauge.TreeIncidence.stages
/-- info: 'SmithGauge.TreeIncidence.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.stages

#check SmithGauge.TreeIncidence.product_le
/-- info: 'SmithGauge.TreeIncidence.product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.product_le

#check SmithGauge.TreeIncidence.product_eq
/-- info: 'SmithGauge.TreeIncidence.product_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.product_eq

#check SmithGauge.TreeIncidence.stages_add
/-- info: 'SmithGauge.TreeIncidence.stages_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.stages_add

#check SmithGauge.TreeIncidence.upper
/-- info: 'SmithGauge.TreeIncidence.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.upper

#check SmithGauge.treePrice_zero
/-- info: 'SmithGauge.treePrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.treePrice_zero

#check SmithGauge.TreeIncidence.envelope
/-- info: 'SmithGauge.TreeIncidence.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.envelope

#check SmithGauge.TreeIncidence.price_le
/-- info: 'SmithGauge.TreeIncidence.price_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.price_le

#check SmithGauge.TreeIncidence.price_eq
/-- info: 'SmithGauge.TreeIncidence.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.price_eq

#check SmithGauge.SparseAtEnds.detection
/-- info: 'SmithGauge.SparseAtEnds.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.SparseAtEnds.detection

#check SmithGauge.TreeIncidence.price_of_sparse
/-- info: 'SmithGauge.TreeIncidence.price_of_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.price_of_sparse

#check SmithMixed.Flag.Joint.BlockWord.Initial.rigid
/-- info: 'SmithMixed.Flag.Joint.BlockWord.Initial.rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.BlockWord.Initial.rigid

#check SmithMixed.Flag.Joint.BlockWord.Pattern.leading
/-- info: 'SmithMixed.Flag.Joint.BlockWord.Pattern.leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.BlockWord.Pattern.leading

#check SmithMixed.Flag.Joint.BlockWord.anagram_count
/-- info: 'SmithMixed.Flag.Joint.BlockWord.anagram_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.BlockWord.anagram_count

#check SmithMixed.Flag.Joint.BlockWord.exact_mass
/-- info: 'SmithMixed.Flag.Joint.BlockWord.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.BlockWord.exact_mass

#check SmithMixed.Flag.Joint.BlockWord.Pattern.eventually
/-- info: 'SmithMixed.Flag.Joint.BlockWord.Pattern.eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.BlockWord.Pattern.eventually

#check SmithMixed.Flag.Joint.RationalColumns.detection
/-- info: 'SmithMixed.Flag.Joint.RationalColumns.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalColumns.detection

#check SmithMixed.Flag.Joint.FiniteDetection.detection
/-- info: 'SmithMixed.Flag.Joint.FiniteDetection.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.FiniteDetection.detection

#check SmithMixed.Flag.Joint.SparseColumns.finite
/-- info: 'SmithMixed.Flag.Joint.SparseColumns.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.SparseColumns.finite

#check SmithMixed.Flag.Joint.RationalSparse.detection
/-- info: 'SmithMixed.Flag.Joint.RationalSparse.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalSparse.detection

#check SmithMixed.Flag.Joint.Detection.balanced
/-- info: 'SmithMixed.Flag.Joint.Detection.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Detection.balanced

#check SmithMixed.Flag.Joint.FreeAlternating.expansion
/-- info: 'SmithMixed.Flag.Joint.FreeAlternating.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.FreeAlternating.expansion

#check SmithMixed.Flag.Joint.select_orbit
/-- info: 'SmithMixed.Flag.Joint.select_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.select_orbit

#check SmithMixed.Flag.Joint.alternating_of_columns
/-- info: 'SmithMixed.Flag.Joint.alternating_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.alternating_of_columns

#check SmithMixed.Flag.Joint.RationalFree.sparse
/-- info: 'SmithMixed.Flag.Joint.RationalFree.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalFree.sparse

#check SmithMixed.Flag.Joint.RationalFree.detection
/-- info: 'SmithMixed.Flag.Joint.RationalFree.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.RationalFree.detection

#check GrowthSpreadNext.total
/-- info: 'GrowthSpreadNext.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.total

#check GrowthSpreadNext.row
/-- info: 'GrowthSpreadNext.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.row

#check GrowthSpreadNext.part_bound
/-- info: 'GrowthSpreadNext.part_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.part_bound

#check GrowthSpreadNext.choose_projector
/-- info: 'GrowthSpreadNext.choose_projector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.choose_projector

#check GrowthSpreadNext.tests
/-- info: 'GrowthSpreadNext.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.tests

#check GrowthSpreadNext.witness_trace
/-- info: 'GrowthSpreadNext.witness_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.witness_trace

#check GrowthSpreadNext.rank_bounds
/-- info: 'GrowthSpreadNext.rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.rank_bounds

#check GrowthSpreadNext.spread
/-- info: 'GrowthSpreadNext.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.spread

#check GrowthSpreadNext.common_subset
/-- info: 'GrowthSpreadNext.common_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.common_subset

#check GrowthSpreadNext.independent
/-- info: 'GrowthSpreadNext.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpreadNext.independent

#check GrowthRoute.batches
/-- info: 'GrowthRoute.batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.batches

#check GrowthRoute.rank_batch
/-- info: 'GrowthRoute.rank_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.rank_batch

#check GrowthRoute.Digits.fourier
/-- info: 'GrowthRoute.Digits.fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Digits.fourier

#check GrowthRoute.Digits.signed_fourier
/-- info: 'GrowthRoute.Digits.signed_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Digits.signed_fourier

#check GrowthRoute.Direct.openai
/-- info: 'GrowthRoute.Direct.openai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Direct.openai

#check GrowthCompensate.sign_sum
/-- info: 'GrowthCompensate.sign_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCompensate.sign_sum

#check GrowthCompensate.compensate
/-- info: 'GrowthCompensate.compensate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCompensate.compensate

#check GrowthCompensate.split_compensate
/-- info: 'GrowthCompensate.split_compensate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCompensate.split_compensate

#check GrowthCompensate.split_growth
/-- info: 'GrowthCompensate.split_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCompensate.split_growth

#check GrowthHollow.dyadic
/-- info: 'GrowthHollow.dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.dyadic

#check GrowthHollow.split_zero
/-- info: 'GrowthHollow.split_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.split_zero

#check GrowthHollow.Flat.split
/-- info: 'GrowthHollow.Flat.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.Flat.split

#check GrowthHollow.pullback
/-- info: 'GrowthHollow.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.pullback

#check GrowthHollow.band
/-- info: 'GrowthHollow.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.band

#check GrowthHollow.simultaneous
/-- info: 'GrowthHollow.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.simultaneous

#check GrowthHollow.lift_nil
/-- info: 'GrowthHollow.lift_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.lift_nil

#check GrowthHollow.Prepared.split
/-- info: 'GrowthHollow.Prepared.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.Prepared.split

#check GrowthHollow.compensate_prepared
/-- info: 'GrowthHollow.compensate_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthHollow.compensate_prepared

#check GrowthRoute.label_match
/-- info: 'GrowthRoute.label_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.label_match

#check GrowthRoute.rank_match
/-- info: 'GrowthRoute.rank_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.rank_match

#check GrowthRoute.all_match
/-- info: 'GrowthRoute.all_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.all_match

#check GrowthRoute.Mixed.mask_directed
/-- info: 'GrowthRoute.Mixed.mask_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.mask_directed

#check GrowthRoute.Mixed.charge_bound
/-- info: 'GrowthRoute.Mixed.charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.charge_bound

#check GrowthRoute.Mixed.covered
/-- info: 'GrowthRoute.Mixed.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.covered

#check GrowthRoute.Mixed.freq_main
/-- info: 'GrowthRoute.Mixed.freq_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.freq_main

#check GrowthRoute.Mixed.cancel
/-- info: 'GrowthRoute.Mixed.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.cancel

#check GrowthRoute.Mixed.coeff_test
/-- info: 'GrowthRoute.Mixed.coeff_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.coeff_test

#check GrowthRoute.Mixed.kernel_diag
/-- info: 'GrowthRoute.Mixed.kernel_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.kernel_diag

#check GrowthRoute.Mixed.one
/-- info: 'GrowthRoute.Mixed.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.one

#check GrowthRoute.Mixed.openai
/-- info: 'GrowthRoute.Mixed.openai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.openai

#check GrowthRoute.Mixed.budget
/-- info: 'GrowthRoute.Mixed.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRoute.Mixed.budget

#check GrowthFront.retain
/-- info: 'GrowthFront.retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.retain

#check GrowthFront.residual
/-- info: 'GrowthFront.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.residual

#check GrowthFront.step
/-- info: 'GrowthFront.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.step

#check GrowthFront.clip
/-- info: 'GrowthFront.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.clip

#check GrowthFront.partner
/-- info: 'GrowthFront.partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.partner

#check GrowthFront.pick
/-- info: 'GrowthFront.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.pick

#check GrowthFront.matching
/-- info: 'GrowthFront.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.matching

#check GrowthFront.flow_bound
/-- info: 'GrowthFront.flow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.flow_bound

#check GrowthFront.edge_amplitude
/-- info: 'GrowthFront.edge_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.edge_amplitude

#check GrowthFront.pressure
/-- info: 'GrowthFront.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.pressure

#check GrowthFront.cover
/-- info: 'GrowthFront.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.cover

#check GrowthFront.strong_info
/-- info: 'GrowthFront.strong_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.strong_info

#check GrowthFront.fixed_matching
/-- info: 'GrowthFront.fixed_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.fixed_matching

#check GrowthInternal.one_rank
/-- info: 'GrowthInternal.one_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.one_rank

#check GrowthInternal.one
/-- info: 'GrowthInternal.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.one

#check GrowthInternal.stable
/-- info: 'GrowthInternal.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.stable

#check GrowthInternal.robust
/-- info: 'GrowthInternal.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.robust

#check GrowthInternal.openai
/-- info: 'GrowthInternal.openai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.openai

#check GrowthInternal.square
/-- info: 'GrowthInternal.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.square

#check GrowthInternal.weighted
/-- info: 'GrowthInternal.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.weighted

#check GrowthInternal.rank_price
/-- info: 'GrowthInternal.rank_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.rank_price

#check GrowthInternal.exact_weight
/-- info: 'GrowthInternal.exact_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.exact_weight

#check GrowthInternal.concentration
/-- info: 'GrowthInternal.concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.concentration

#check GrowthInternal.baseline
/-- info: 'GrowthInternal.baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.baseline

#check GrowthInternal.active_concentration
/-- info: 'GrowthInternal.active_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.active_concentration

#check GrowthInternal.elementary_cost
/-- info: 'GrowthInternal.elementary_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.elementary_cost

#check GrowthInternal.elementary_value
/-- info: 'GrowthInternal.elementary_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.elementary_value

#check GrowthInternal.optimal
/-- info: 'GrowthInternal.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.optimal

#check GrowthLocal.local_bound
/-- info: 'GrowthLocal.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLocal.local_bound

#check GrowthLocal.total
/-- info: 'GrowthLocal.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLocal.total

#check GrowthLocal.sparse
/-- info: 'GrowthLocal.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLocal.sparse

#check GrowthLocal.masked
/-- info: 'GrowthLocal.masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLocal.masked

#check SmithGauge.fee_compare
/-- info: 'SmithGauge.fee_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.fee_compare

#check SmithGauge.scaled_prefix
/-- info: 'SmithGauge.scaled_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.scaled_prefix

#check SmithGauge.scaled_edge
/-- info: 'SmithGauge.scaled_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.scaled_edge

#check SmithGauge.scale_cost
/-- info: 'SmithGauge.scale_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.scale_cost

#check SmithGauge.FullCuts.convex_rate
/-- info: 'SmithGauge.FullCuts.convex_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.convex_rate

#check SmithGauge.TreeIncidence.convex_rate
/-- info: 'SmithGauge.TreeIncidence.convex_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.convex_rate

#check SmithGauge.TreeIncidence.excess_anti
/-- info: 'SmithGauge.TreeIncidence.excess_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.excess_anti

#check SmithGauge.TreeIncidence.local_limit
/-- info: 'SmithGauge.TreeIncidence.local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.local_limit

#check SmithGauge.Covered.bound
/-- info: 'SmithGauge.Covered.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Covered.bound

#check SmithGauge.Covered.rate_bound
/-- info: 'SmithGauge.Covered.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Covered.rate_bound

#check SmithGauge.TreeIncidence.support_upper
/-- info: 'SmithGauge.TreeIncidence.support_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.support_upper

#check SmithGauge.TreeIncidence.support_price
/-- info: 'SmithGauge.TreeIncidence.support_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.support_price

#check SmithGauge.TreeIncidence.support_nonneg
/-- info: 'SmithGauge.TreeIncidence.support_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.support_nonneg

#check SmithGauge.descend
/-- info: 'SmithGauge.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.descend

#check SmithGauge.support_map
/-- info: 'SmithGauge.support_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.support_map

#check SmithGauge.support_same
/-- info: 'SmithGauge.support_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.support_same

#check SmithGauge.TreeIncidence.geometric_price
/-- info: 'SmithGauge.TreeIncidence.geometric_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.geometric_price

#check SmithGauge.TreeIncidence.price_of_rows
/-- info: 'SmithGauge.TreeIncidence.price_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.price_of_rows

#check SmithGauge.Adelic.fee_average
/-- info: 'SmithGauge.Adelic.fee_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.fee_average

#check SmithGauge.Adelic.aggregate
/-- info: 'SmithGauge.Adelic.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.aggregate

#check SmithGauge.Adelic.charge
/-- info: 'SmithGauge.Adelic.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.charge

#check SmithGauge.Adelic.compare
/-- info: 'SmithGauge.Adelic.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.compare

#check SmithGauge.Adelic.Admits.lower
/-- info: 'SmithGauge.Adelic.Admits.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.Admits.lower

#check SmithGauge.Adelic.approximate
/-- info: 'SmithGauge.Adelic.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.approximate

#check SmithGauge.Adelic.infima
/-- info: 'SmithGauge.Adelic.infima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.infima

#check SmithGauge.Adelic.diagonal
/-- info: 'SmithGauge.Adelic.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.diagonal

#check SmithGauge.Adelic.diagonal_infima
/-- info: 'SmithGauge.Adelic.diagonal_infima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Adelic.diagonal_infima

#check SmithMixed.Flag.Joint.Highest.Fixed.relations
/-- info: 'SmithMixed.Flag.Joint.Highest.Fixed.relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Fixed.relations

#check SmithMixed.Flag.Joint.Highest.Relations.ballot
/-- info: 'SmithMixed.Flag.Joint.Highest.Relations.ballot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Relations.ballot

#check SmithMixed.Flag.Joint.Highest.fixed_diagram
/-- info: 'SmithMixed.Flag.Joint.Highest.fixed_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.fixed_diagram

#check SmithMixed.Flag.Joint.Highest.JointRelations.extract
/-- info: 'SmithMixed.Flag.Joint.Highest.JointRelations.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.JointRelations.extract

#check SmithMixed.Flag.Joint.Highest.SparseHit.alternating
/-- info: 'SmithMixed.Flag.Joint.Highest.SparseHit.alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.SparseHit.alternating

#check SmithMixed.Flag.Joint.Highest.hit_iff
/-- info: 'SmithMixed.Flag.Joint.Highest.hit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.hit_iff

#check SmithMixed.Flag.Joint.Highest.RationalRows.sparse
/-- info: 'SmithMixed.Flag.Joint.Highest.RationalRows.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.RationalRows.sparse

#check SmithMixed.Flag.Joint.Highest.RationalRows.detection
/-- info: 'SmithMixed.Flag.Joint.Highest.RationalRows.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.RationalRows.detection

#check SmithMixed.Flag.Joint.Highest.relations_iff_fixed
/-- info: 'SmithMixed.Flag.Joint.Highest.relations_iff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.relations_iff_fixed

#check SmithMixed.Flag.Joint.Highest.joint_span
/-- info: 'SmithMixed.Flag.Joint.Highest.joint_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.joint_span

#check SmithMixed.Flag.Joint.Highest.hit_iff_standard
/-- info: 'SmithMixed.Flag.Joint.Highest.hit_iff_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.hit_iff_standard

#check SmithMixed.Flag.Joint.Highest.sparseRows_map_iff
/-- info: 'SmithMixed.Flag.Joint.Highest.sparseRows_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.sparseRows_map_iff

#check SmithMixed.Flag.Joint.Highest.SparseRows.geometric
/-- info: 'SmithMixed.Flag.Joint.Highest.SparseRows.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.SparseRows.geometric

#check SmithMixed.Flag.Joint.Highest.RationalRows.geometric_iff
/-- info: 'SmithMixed.Flag.Joint.Highest.RationalRows.geometric_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.RationalRows.geometric_iff

#check SmithMixed.Flag.Joint.Highest.joint_independent
/-- info: 'SmithMixed.Flag.Joint.Highest.joint_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.joint_independent

#check SmithMixed.Flag.Joint.Highest.constraint_rank
/-- info: 'SmithMixed.Flag.Joint.Highest.constraint_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.constraint_rank

#check SmithMixed.Flag.Joint.Highest.torus.content
/-- info: 'SmithMixed.Flag.Joint.Highest.torus.content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.torus.content

#check SmithMixed.Flag.Joint.Highest.Lift.rows
/-- info: 'SmithMixed.Flag.Joint.Highest.Lift.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Lift.rows

#check GrowthFront.budget
/-- info: 'GrowthFront.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFront.budget

#check GrowthInternal.rank_active
/-- info: 'GrowthInternal.rank_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.rank_active

#check GrowthInternal.rankAt_active
/-- info: 'GrowthInternal.rankAt_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthInternal.rankAt_active

#check GrowthBatch.shifts
/-- info: 'GrowthBatch.shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.shifts

#check GrowthBatch.product
/-- info: 'GrowthBatch.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.product

#check GrowthBatch.balanced
/-- info: 'GrowthBatch.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.balanced

#check GrowthBatch.compose
/-- info: 'GrowthBatch.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.compose

#check GrowthBatch.Independent.fuse
/-- info: 'GrowthBatch.Independent.fuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Independent.fuse

#check GrowthBatch.separated
/-- info: 'GrowthBatch.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.separated

#check GrowthBatch.Parallel.iterate
/-- info: 'GrowthBatch.Parallel.iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Parallel.iterate

#check GrowthBatch.rectangular
/-- info: 'GrowthBatch.rectangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.rectangular

#check GrowthBatch.full_recomposition
/-- info: 'GrowthBatch.full_recomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.full_recomposition

#check GrowthBatch.Independent.monomial
/-- info: 'GrowthBatch.Independent.monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Independent.monomial

#check GrowthBatch.Independent.threshold
/-- info: 'GrowthBatch.Independent.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Independent.threshold

#check GrowthBatch.composeMM
/-- info: 'GrowthBatch.composeMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.composeMM

#check GrowthBatch.pick
/-- info: 'GrowthBatch.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.pick

#check GrowthBatch.signs
/-- info: 'GrowthBatch.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.signs

#check GrowthBatch.square
/-- info: 'GrowthBatch.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.square

#check GrowthBatch.Parallel.step
/-- info: 'GrowthBatch.Parallel.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Parallel.step

#check GrowthBatch.Parallel.power
/-- info: 'GrowthBatch.Parallel.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Parallel.power

#check GrowthBatch.Simultaneous.monomial
/-- info: 'GrowthBatch.Simultaneous.monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Simultaneous.monomial

#check GrowthBatch.Simultaneous.threshold
/-- info: 'GrowthBatch.Simultaneous.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBatch.Simultaneous.threshold

#check GrowthChain.clipped
/-- info: 'GrowthChain.clipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.clipped

#check GrowthChain.raw_bound
/-- info: 'GrowthChain.raw_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.raw_bound

#check GrowthChain.avoid
/-- info: 'GrowthChain.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.avoid

#check GrowthChain.small_charge
/-- info: 'GrowthChain.small_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.small_charge

#check GrowthChain.charge_bound
/-- info: 'GrowthChain.charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.charge_bound

#check GrowthChain.choice
/-- info: 'GrowthChain.choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.choice

#check GrowthChain.cover_row
/-- info: 'GrowthChain.cover_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.cover_row

#check GrowthChain.cover_bound
/-- info: 'GrowthChain.cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.cover_bound

#check GrowthChain.low_matching
/-- info: 'GrowthChain.low_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.low_matching

#check GrowthChain.low_budget
/-- info: 'GrowthChain.low_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.low_budget

#check GrowthChain.fixed_matching
/-- info: 'GrowthChain.fixed_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.fixed_matching

#check GrowthChain.budget
/-- info: 'GrowthChain.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.budget

#check GrowthChain.select_low
/-- info: 'GrowthChain.select_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.select_low

#check GrowthChain.select_budget
/-- info: 'GrowthChain.select_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.select_budget

#check GrowthChain.cover_weight
/-- info: 'GrowthChain.cover_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.cover_weight

#check GrowthChain.tail_budget
/-- info: 'GrowthChain.tail_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChain.tail_budget

#check GrowthFold.rank
/-- info: 'GrowthFold.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.rank

#check GrowthFold.exact_fold
/-- info: 'GrowthFold.exact_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.exact_fold

#check GrowthFold.trace
/-- info: 'GrowthFold.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.trace

#check GrowthFold.certificate
/-- info: 'GrowthFold.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.certificate

#check GrowthFold.count
/-- info: 'GrowthFold.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.count

#check GrowthFold.two
/-- info: 'GrowthFold.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.two

#check GrowthFold.clip
/-- info: 'GrowthFold.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.clip

#check GrowthFold.change_second
/-- info: 'GrowthFold.change_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.change_second

#check GrowthFold.switch_last
/-- info: 'GrowthFold.switch_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.switch_last

#check GrowthFold.family
/-- info: 'GrowthFold.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.family

#check GrowthFold.budget
/-- info: 'GrowthFold.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.budget

#check GrowthFold.asymptotic
/-- info: 'GrowthFold.asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.asymptotic

#check GrowthFold.normalized
/-- info: 'GrowthFold.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.normalized

#check GrowthFold.raw
/-- info: 'GrowthFold.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.raw

#check GrowthFold.algorithm
/-- info: 'GrowthFold.algorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.algorithm

#check GrowthFold.residual_norm
/-- info: 'GrowthFold.residual_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.residual_norm

#check GrowthFold.trace_error
/-- info: 'GrowthFold.trace_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.trace_error

#check GrowthFold.common
/-- info: 'GrowthFold.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFold.common

#check SmithMixed.Flag.Joint.Highest.Cov.splice
/-- info: 'SmithMixed.Flag.Joint.Highest.Cov.splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Cov.splice

#check SmithMixed.Flag.Joint.Highest.close_eval
/-- info: 'SmithMixed.Flag.Joint.Highest.close_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.close_eval

#check SmithMixed.Flag.Joint.Highest.Realizes.lift
/-- info: 'SmithMixed.Flag.Joint.Highest.Realizes.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Realizes.lift

#check SmithMixed.Flag.Joint.Highest.Realizes.one_lift
/-- info: 'SmithMixed.Flag.Joint.Highest.Realizes.one_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Realizes.one_lift

#check SmithMixed.Flag.Joint.Highest.loose_product
/-- info: 'SmithMixed.Flag.Joint.Highest.loose_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.loose_product

#check SmithMixed.Flag.Joint.Highest.Degree.contract_coefficients
/-- info: 'SmithMixed.Flag.Joint.Highest.Degree.contract_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Degree.contract_coefficients

#check SmithMixed.Flag.Joint.Highest.Degree.change
/-- info: 'SmithMixed.Flag.Joint.Highest.Degree.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Degree.change

#check SmithMixed.Flag.Joint.Highest.MatrixBlock.lift
/-- info: 'SmithMixed.Flag.Joint.Highest.MatrixBlock.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.MatrixBlock.lift

#check SmithMixed.Flag.Joint.Highest.RationalMatrix.rows
/-- info: 'SmithMixed.Flag.Joint.Highest.RationalMatrix.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.RationalMatrix.rows

#check SmithMixed.Flag.Joint.Highest.RationalPolynomial.rows
/-- info: 'SmithMixed.Flag.Joint.Highest.RationalPolynomial.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.RationalPolynomial.rows

#check SmithMixed.Flag.Joint.Highest.leading_lift
/-- info: 'SmithMixed.Flag.Joint.Highest.leading_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.leading_lift

#check SmithMixed.Flag.Joint.Highest.leading_rows
/-- info: 'SmithMixed.Flag.Joint.Highest.leading_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.leading_rows

#check SmithMixed.Flag.Joint.Highest.leading_geometric
/-- info: 'SmithMixed.Flag.Joint.Highest.leading_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.leading_geometric

#check SmithMixed.Flag.Joint.Highest.Degree.expand
/-- info: 'SmithMixed.Flag.Joint.Highest.Degree.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Degree.expand

#check SmithMixed.Flag.Joint.Highest.Degree.diagonal
/-- info: 'SmithMixed.Flag.Joint.Highest.Degree.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Degree.diagonal

#check SmithMixed.Flag.Joint.Highest.Semi.relations
/-- info: 'SmithMixed.Flag.Joint.Highest.Semi.relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Semi.relations

#check SmithMixed.Flag.Joint.Highest.Semi.lift
/-- info: 'SmithMixed.Flag.Joint.Highest.Semi.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Semi.lift

#check SmithMixed.Flag.Joint.Highest.Semi.rows
/-- info: 'SmithMixed.Flag.Joint.Highest.Semi.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Semi.rows

#check SmithMixed.Flag.Joint.Highest.detect_word
/-- info: 'SmithMixed.Flag.Joint.Highest.detect_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.detect_word

#check SmithMixed.Flag.Joint.Highest.probe_relations
/-- info: 'SmithMixed.Flag.Joint.Highest.probe_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.probe_relations

#check SmithMixed.Flag.Joint.Highest.merge_rows_iff
/-- info: 'SmithMixed.Flag.Joint.Highest.merge_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.merge_rows_iff

#check SmithMixed.Flag.Joint.Highest.passive_spans
/-- info: 'SmithMixed.Flag.Joint.Highest.passive_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.passive_spans

#check SmithMixed.Flag.Joint.Highest.one_rows
/-- info: 'SmithMixed.Flag.Joint.Highest.one_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.one_rows

#check SmithMixed.Flag.Joint.Highest.rationalRows_subsingleton
/-- info: 'SmithMixed.Flag.Joint.Highest.rationalRows_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.rationalRows_subsingleton

#check SmithMixed.Flag.Joint.Highest.rationalRows_one
/-- info: 'SmithMixed.Flag.Joint.Highest.rationalRows_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.rationalRows_one

#check SmithMixed.Flag.Joint.Highest.mask_product
/-- info: 'SmithMixed.Flag.Joint.Highest.mask_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.mask_product

#check SmithMixed.Flag.Joint.Highest.contract_combine
/-- info: 'SmithMixed.Flag.Joint.Highest.contract_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.contract_combine

#check SmithMixed.Flag.Joint.Highest.Realizes.pow
/-- info: 'SmithMixed.Flag.Joint.Highest.Realizes.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.Realizes.pow

#check SmithMixed.Flag.Joint.Highest.sample
/-- info: 'SmithMixed.Flag.Joint.Highest.sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.sample

#check SmithMixed.Flag.Joint.Highest.lift_of_one
/-- info: 'SmithMixed.Flag.Joint.Highest.lift_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.lift_of_one

#check SmithMixed.Flag.Joint.Highest.passive_basis
/-- info: 'SmithMixed.Flag.Joint.Highest.passive_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.passive_basis

#check SmithMixed.Flag.Joint.Highest.full_slice
/-- info: 'SmithMixed.Flag.Joint.Highest.full_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Highest.full_slice

#check SmithPivotFlag.decompose
/-- info: 'SmithPivotFlag.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithPivotFlag.decompose

#check SmithPivotFlag.flag
/-- info: 'SmithPivotFlag.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithPivotFlag.flag

#check SmithPivotFlag.minor_le
/-- info: 'SmithPivotFlag.minor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithPivotFlag.minor_le

#check SmithPivotFlag.optimal
/-- info: 'SmithPivotFlag.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithPivotFlag.optimal

#check SmithGauge.Reduction.almost_all
/-- info: 'SmithGauge.Reduction.almost_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.almost_all

#check SmithGauge.Reduction.generic_model
/-- info: 'SmithGauge.Reduction.generic_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.generic_model

#check SmithGauge.Reduction.partition
/-- info: 'SmithGauge.Reduction.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.partition

#check SmithGauge.Reduction.good
/-- info: 'SmithGauge.Reduction.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.good

#check SmithGauge.Reduction.denominator
/-- info: 'SmithGauge.Reduction.denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.denominator

#check SmithGauge.Reduction.matched
/-- info: 'SmithGauge.Reduction.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.matched

#check SmithGauge.Reduction.uniform_one
/-- info: 'SmithGauge.Reduction.uniform_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.uniform_one

#check SmithGauge.Reduction.local_scores
/-- info: 'SmithGauge.Reduction.local_scores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.local_scores

#check SmithGauge.Reduction.minor_unit
/-- info: 'SmithGauge.Reduction.minor_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.minor_unit

#check SmithGauge.Reduction.point
/-- info: 'SmithGauge.Reduction.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.point

#check SmithGauge.Reduction.lower
/-- info: 'SmithGauge.Reduction.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.lower

#check SmithGauge.Reduction.equality
/-- info: 'SmithGauge.Reduction.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.equality

#check SmithGauge.Reduction.finite_inputs
/-- info: 'SmithGauge.Reduction.finite_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.finite_inputs

#check SmithGauge.Reduction.site
/-- info: 'SmithGauge.Reduction.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.site

#check SmithGauge.Reduction.uniform
/-- info: 'SmithGauge.Reduction.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.uniform

#check SmithGauge.Reduction.bounded
/-- info: 'SmithGauge.Reduction.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.bounded

#check SmithGauge.Reduction.costs
/-- info: 'SmithGauge.Reduction.costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Reduction.costs

#check GrowthCross.arm_of_witness
/-- info: 'GrowthCross.arm_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.arm_of_witness

#check GrowthCross.matching
/-- info: 'GrowthCross.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.matching

#check GrowthCross.budget
/-- info: 'GrowthCross.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.budget

#check GrowthCross.cost
/-- info: 'GrowthCross.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.cost

#check GrowthCross.row_pressure
/-- info: 'GrowthCross.row_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.row_pressure

#check GrowthCross.find
/-- info: 'GrowthCross.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.find

#check GrowthCross.pick
/-- info: 'GrowthCross.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.pick

#check GrowthCross.harmonic_cost
/-- info: 'GrowthCross.harmonic_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.harmonic_cost

#check GrowthCross.harmonic_matching
/-- info: 'GrowthCross.harmonic_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.harmonic_matching

#check GrowthCross.leak
/-- info: 'GrowthCross.leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.leak

#check GrowthCross.subset_budget
/-- info: 'GrowthCross.subset_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.subset_budget

#check GrowthCross.witness
/-- info: 'GrowthCross.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.witness

#check GrowthCross.fork_shape
/-- info: 'GrowthCross.fork_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.fork_shape

#check GrowthCross.select_low
/-- info: 'GrowthCross.select_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.select_low

#check GrowthCross.select_budget
/-- info: 'GrowthCross.select_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.select_budget

#check GrowthCross.angle
/-- info: 'GrowthCross.angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.angle

#check GrowthFusion.Frame.batch
/-- info: 'GrowthFusion.Frame.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Frame.batch

#check GrowthFusion.Frame.fusion
/-- info: 'GrowthFusion.Frame.fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Frame.fusion

#check GrowthFusion.balanced
/-- info: 'GrowthFusion.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.balanced

#check GrowthFusion.frequencies
/-- info: 'GrowthFusion.frequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.frequencies

#check GrowthFusion.clip
/-- info: 'GrowthFusion.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.clip

#check GrowthFusion.weighted
/-- info: 'GrowthFusion.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.weighted

#check GrowthFusion.Frame.dual
/-- info: 'GrowthFusion.Frame.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Frame.dual

#check GrowthFusion.fibers
/-- info: 'GrowthFusion.fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.fibers

#check GrowthFusion.internal
/-- info: 'GrowthFusion.internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.internal

#check GrowthFusion.internal_maps
/-- info: 'GrowthFusion.internal_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.internal_maps

#check GrowthFusion.labels
/-- info: 'GrowthFusion.labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.labels

#check GrowthFusion.Frame.lower
/-- info: 'GrowthFusion.Frame.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Frame.lower

#check GrowthFusion.maps
/-- info: 'GrowthFusion.maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.maps

#check GrowthFusion.factor_coeff
/-- info: 'GrowthFusion.factor_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.factor_coeff

#check GrowthFusion.openai
/-- info: 'GrowthFusion.openai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.openai

#check GrowthFusion.support
/-- info: 'GrowthFusion.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.support

#check GrowthFusion.moments
/-- info: 'GrowthFusion.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.moments

#check GrowthFusion.recompile
/-- info: 'GrowthFusion.recompile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.recompile

#check GrowthFusion.sizes
/-- info: 'GrowthFusion.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.sizes

#check GrowthFusion.matched_test
/-- info: 'GrowthFusion.matched_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.matched_test

#check GrowthFusion.Frame.upper
/-- info: 'GrowthFusion.Frame.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Frame.upper

#check GrowthSpill.action
/-- info: 'GrowthSpill.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.action

#check GrowthSpill.projR
/-- info: 'GrowthSpill.projR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.projR

#check GrowthSpill.algorithm
/-- info: 'GrowthSpill.algorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.algorithm

#check GrowthSpill.capped
/-- info: 'GrowthSpill.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.capped

#check GrowthSpill.one
/-- info: 'GrowthSpill.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.one

#check GrowthSpill.testL
/-- info: 'GrowthSpill.testL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.testL

#check GrowthSpill.testR
/-- info: 'GrowthSpill.testR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.testR

#check GrowthSpill.clip
/-- info: 'GrowthSpill.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.clip

#check GrowthSpill.one_family
/-- info: 'GrowthSpill.one_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.one_family

#check GrowthSpill.flat_tail
/-- info: 'GrowthSpill.flat_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.flat_tail

#check GrowthSpill.exponent
/-- info: 'GrowthSpill.exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.exponent

#check GrowthSpill.family
/-- info: 'GrowthSpill.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.family

#check GrowthSpill.basic
/-- info: 'GrowthSpill.basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.basic

#check GrowthSpill.tradeoff
/-- info: 'GrowthSpill.tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.tradeoff

#check GrowthSpill.rank_sum
/-- info: 'GrowthSpill.rank_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.rank_sum

#check GrowthSpill.image_proj
/-- info: 'GrowthSpill.image_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.image_proj

#check GrowthSpill.trace_test
/-- info: 'GrowthSpill.trace_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.trace_test

#check GrowthSpill.raw
/-- info: 'GrowthSpill.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.raw

#check GrowthSpill.bound
/-- info: 'GrowthSpill.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.bound

#check GrowthSpill.finite_gap
/-- info: 'GrowthSpill.finite_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.finite_gap

#check GrowthSpill.head_rank
/-- info: 'GrowthSpill.head_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.head_rank

#check GrowthSpill.spectral
/-- info: 'GrowthSpill.spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.spectral

#check GrowthSpill.weighted
/-- info: 'GrowthSpill.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.weighted

#check GrowthSpill.ordinary
/-- info: 'GrowthSpill.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.ordinary

#check GrowthSpill.negative
/-- info: 'GrowthSpill.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.negative

#check GrowthSpill.entire
/-- info: 'GrowthSpill.entire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.entire

#check GrowthSpill.kept
/-- info: 'GrowthSpill.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.kept

#check GrowthSpill.test
/-- info: 'GrowthSpill.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.test

#check SmithMixed.Flag.Bridge.Two.cross
/-- info: 'SmithMixed.Flag.Bridge.Two.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Two.cross

#check SmithMixed.Flag.Bridge.pivot_cost
/-- info: 'SmithMixed.Flag.Bridge.pivot_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.pivot_cost

#check SmithMixed.Flag.Bridge.ordered
/-- info: 'SmithMixed.Flag.Bridge.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.ordered

#check SmithMixed.Flag.Bridge.product
/-- info: 'SmithMixed.Flag.Bridge.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.product

#check SmithMixed.Flag.Bridge.pivot_mass
/-- info: 'SmithMixed.Flag.Bridge.pivot_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.pivot_mass

#check SmithMixed.Flag.Bridge.of_cuts
/-- info: 'SmithMixed.Flag.Bridge.of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.of_cuts

#check SmithMixed.Flag.Bridge.box_bound
/-- info: 'SmithMixed.Flag.Bridge.box_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.box_bound

#check SmithMixed.Flag.Bridge.mixed_small
/-- info: 'SmithMixed.Flag.Bridge.mixed_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.mixed_small

#check SmithGauge.balanced_join_small
/-- info: 'SmithGauge.balanced_join_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.balanced_join_small

#check SmithGauge.certified_add_small
/-- info: 'SmithGauge.certified_add_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_small

#check SmithGauge.TreeIncidence.path_price
/-- info: 'SmithGauge.TreeIncidence.path_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.path_price

#check SmithGauge.TreeIncidence.price_detection_branch
/-- info: 'SmithGauge.TreeIncidence.price_detection_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.price_detection_branch

#check SmithGauge.TreeIncidence.path_stages
/-- info: 'SmithGauge.TreeIncidence.path_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.path_stages

#check SmithMixed.Flag.Bridge.eliminate
/-- info: 'SmithMixed.Flag.Bridge.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.eliminate

#check SmithMixed.Flag.Bridge.transfer
/-- info: 'SmithMixed.Flag.Bridge.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.transfer

#check SmithMixed.Flag.Bridge.expand
/-- info: 'SmithMixed.Flag.Bridge.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.expand

#check SmithGauge.Limit.support_add
/-- info: 'SmithGauge.Limit.support_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.support_add

#check SmithGauge.Limit.tangent_add
/-- info: 'SmithGauge.Limit.tangent_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.tangent_add

#check SmithGauge.Limit.rate_of_branches
/-- info: 'SmithGauge.Limit.rate_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.rate_of_branches

#check SmithGauge.Limit.path_support
/-- info: 'SmithGauge.Limit.path_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.path_support

#check SmithGauge.Limit.path_slope
/-- info: 'SmithGauge.Limit.path_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.path_slope

#check SmithMixed.Flag.Bridge.grid_bound
/-- info: 'SmithMixed.Flag.Bridge.grid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.grid_bound

#check SmithMixed.Flag.Bridge.Two.mixed
/-- info: 'SmithMixed.Flag.Bridge.Two.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Two.mixed

#check SmithMixed.Flag.Bridge.Two.balanced
/-- info: 'SmithMixed.Flag.Bridge.Two.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Two.balanced

#check SmithMixed.Flag.Bridge.uniform_two
/-- info: 'SmithMixed.Flag.Bridge.uniform_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.uniform_two

#check SmithGauge.Limit.lower_rate
/-- info: 'SmithGauge.Limit.lower_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.lower_rate

#check SmithGauge.Limit.bounds
/-- info: 'SmithGauge.Limit.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.bounds

#check SmithGauge.Limit.finite_place
/-- info: 'SmithGauge.Limit.finite_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.finite_place

#check SmithGauge.Limit.compare_iff
/-- info: 'SmithGauge.Limit.compare_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.compare_iff

#check SmithGauge.Limit.exact_zero
/-- info: 'SmithGauge.Limit.exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.exact_zero

#check SmithGauge.Limit.pay
/-- info: 'SmithGauge.Limit.pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.pay

#check SmithGauge.Limit.matched
/-- info: 'SmithGauge.Limit.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.matched

#check SmithGauge.Limit.site_survives
/-- info: 'SmithGauge.Limit.site_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.site_survives

#check SmithGauge.Limit.uniform
/-- info: 'SmithGauge.Limit.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.uniform

#check SmithGauge.Limit.orbit
/-- info: 'SmithGauge.Limit.orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.orbit

#check SmithGauge.Limit.site
/-- info: 'SmithGauge.Limit.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.site

#check SmithGauge.Limit.first_order
/-- info: 'SmithGauge.Limit.first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.first_order

#check SmithGauge.Limit.survives
/-- info: 'SmithGauge.Limit.survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.survives

#check SmithGauge.Limit.pair_survives
/-- info: 'SmithGauge.Limit.pair_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.pair_survives

#check SmithGauge.Limit.uniform_error
/-- info: 'SmithGauge.Limit.uniform_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.uniform_error

#check SmithGauge.Limit.varying
/-- info: 'SmithGauge.Limit.varying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.varying

#check SmithGauge.Limit.value
/-- info: 'SmithGauge.Limit.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.value

#check GrowthSpill.choose_independent
/-- info: 'GrowthSpill.choose_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.choose_independent

#check GrowthSpill.applyP_span
/-- info: 'GrowthSpill.applyP_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.applyP_span

#check GrowthSpill.independent
/-- info: 'GrowthSpill.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.independent

#check GrowthSpill.independent_outputs
/-- info: 'GrowthSpill.independent_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.independent_outputs

#check SmithGauge.FullCuts.thin
/-- info: 'SmithGauge.FullCuts.thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.FullCuts.thin

#check SmithGauge.TreeIncidence.thin_product
/-- info: 'SmithGauge.TreeIncidence.thin_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.thin_product

#check SmithGauge.TreeIncidence.thin_price
/-- info: 'SmithGauge.TreeIncidence.thin_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.thin_price

#check SmithGauge.Limit.thin_support_add
/-- info: 'SmithGauge.Limit.thin_support_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.thin_support_add

#check SmithGauge.Limit.thin_tangent_add
/-- info: 'SmithGauge.Limit.thin_tangent_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.thin_tangent_add

#check SmithGauge.Limit.thin_stages
/-- info: 'SmithGauge.Limit.thin_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.thin_stages

#check SmithGauge.Limit.thin_support
/-- info: 'SmithGauge.Limit.thin_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.thin_support

#check SmithGauge.Limit.thin_slope
/-- info: 'SmithGauge.Limit.thin_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.thin_slope

#check SmithMixed.Flag.Bridge.offset_product
/-- info: 'SmithMixed.Flag.Bridge.offset_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.offset_product

#check SmithMixed.Flag.Bridge.one_side
/-- info: 'SmithMixed.Flag.Bridge.one_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.one_side

#check SmithMixed.Flag.Bridge.one_side_balanced
/-- info: 'SmithMixed.Flag.Bridge.one_side_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.one_side_balanced

#check SmithMixed.Flag.Bridge.offset_rest
/-- info: 'SmithMixed.Flag.Bridge.offset_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.offset_rest

#check SmithMixed.Flag.Bridge.stable_rest
/-- info: 'SmithMixed.Flag.Bridge.stable_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.stable_rest

#check SmithMixed.Flag.Bridge.cross_rest
/-- info: 'SmithMixed.Flag.Bridge.cross_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.cross_rest

#check SmithGauge.thin_test
/-- info: 'SmithGauge.thin_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.thin_test

#check GrowthSpill.independent_family
/-- info: 'GrowthSpill.independent_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.independent_family

#check GrowthSpill.critical
/-- info: 'GrowthSpill.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSpill.critical

#check GrowthChord.leverage
/-- info: 'GrowthChord.leverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.leverage

#check GrowthChord.first_sum
/-- info: 'GrowthChord.first_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.first_sum

#check GrowthChord.square_sum
/-- info: 'GrowthChord.square_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.square_sum

#check GrowthChord.signal_penalty
/-- info: 'GrowthChord.signal_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.signal_penalty

#check GrowthChord.family
/-- info: 'GrowthChord.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.family

#check GrowthChord.algorithm
/-- info: 'GrowthChord.algorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.algorithm

#check GrowthChord.response_bound
/-- info: 'GrowthChord.response_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.response_bound

#check GrowthChord.exact_frame
/-- info: 'GrowthChord.exact_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.exact_frame

#check GrowthChord.target_gram
/-- info: 'GrowthChord.target_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.target_gram

#check GrowthChord.polar
/-- info: 'GrowthChord.polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.polar

#check GrowthChord.gap
/-- info: 'GrowthChord.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.gap

#check GrowthChord.gap_penalty
/-- info: 'GrowthChord.gap_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.gap_penalty

#check GrowthChord.interior
/-- info: 'GrowthChord.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.interior

#check GrowthChord.bound
/-- info: 'GrowthChord.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.bound

#check GrowthChord.penalty
/-- info: 'GrowthChord.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.penalty

#check GrowthChord.inverse_penalty
/-- info: 'GrowthChord.inverse_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.inverse_penalty

#check GrowthChord.critical
/-- info: 'GrowthChord.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.critical

#check GrowthChord.moments
/-- info: 'GrowthChord.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.moments

#check GrowthChord.weighted
/-- info: 'GrowthChord.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.weighted

#check GrowthChord.Moments.response
/-- info: 'GrowthChord.Moments.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.Moments.response

#check GrowthChord.half_bound
/-- info: 'GrowthChord.half_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.half_bound

#check GrowthChord.signal_bounds
/-- info: 'GrowthChord.signal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.signal_bounds

#check GrowthChord.signal_gap
/-- info: 'GrowthChord.signal_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.signal_gap

#check GrowthChord.window
/-- info: 'GrowthChord.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.window

#check GrowthChord.many
/-- info: 'GrowthChord.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.many

#check GrowthChord.unit_many
/-- info: 'GrowthChord.unit_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChord.unit_many

#check GrowthCircuit.uniform_of_game
/-- info: 'GrowthCircuit.uniform_of_game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.uniform_of_game

#check GrowthCircuit.uniform
/-- info: 'GrowthCircuit.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.uniform

#check GrowthCircuit.real_dense
/-- info: 'GrowthCircuit.real_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.real_dense

#check GrowthCircuit.complex_dense
/-- info: 'GrowthCircuit.complex_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.complex_dense

#check GrowthCircuit.Dense.literal
/-- info: 'GrowthCircuit.Dense.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Dense.literal

#check GrowthCircuit.Dense.equal
/-- info: 'GrowthCircuit.Dense.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Dense.equal

#check GrowthCircuit.Uniform.extend
/-- info: 'GrowthCircuit.Uniform.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Uniform.extend

#check GrowthCircuit.khintchine
/-- info: 'GrowthCircuit.khintchine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.khintchine

#check GrowthCircuit.convert
/-- info: 'GrowthCircuit.convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.convert

#check GrowthCircuit.spread
/-- info: 'GrowthCircuit.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.spread

#check GrowthCircuit.realify
/-- info: 'GrowthCircuit.realify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.realify

#check GrowthCircuit.flatten
/-- info: 'GrowthCircuit.flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.flatten

#check GrowthCircuit.Uniform.signs
/-- info: 'GrowthCircuit.Uniform.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Uniform.signs

#check GrowthCircuit.Signs.formula
/-- info: 'GrowthCircuit.Signs.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Signs.formula

#check GrowthCircuit.seed_count
/-- info: 'GrowthCircuit.seed_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.seed_count

#check GrowthCircuit.Uniform.power
/-- info: 'GrowthCircuit.Uniform.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Uniform.power

#check GrowthCircuit.read_signs
/-- info: 'GrowthCircuit.read_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.read_signs

#check GrowthCircuit.Uniform.game
/-- info: 'GrowthCircuit.Uniform.game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Uniform.game

#check GrowthCircuit.Uniform.formula
/-- info: 'GrowthCircuit.Uniform.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.Uniform.formula

#check GrowthCircuit.real_uniform
/-- info: 'GrowthCircuit.real_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.real_uniform

#check GrowthCircuit.complex_uniform
/-- info: 'GrowthCircuit.complex_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.complex_uniform

#check GrowthCircuit.walsh
/-- info: 'GrowthCircuit.walsh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.walsh

#check GrowthCircuit.threshold
/-- info: 'GrowthCircuit.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCircuit.threshold

#check GrowthVolume.loss
/-- info: 'GrowthVolume.loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.loss

#check GrowthVolume.robust
/-- info: 'GrowthVolume.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.robust

#check GrowthVolume.isolate
/-- info: 'GrowthVolume.isolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.isolate

#check GrowthVolume.family
/-- info: 'GrowthVolume.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.family

#check GrowthVolume.critical
/-- info: 'GrowthVolume.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.critical

#check GrowthVolume.clip_map
/-- info: 'GrowthVolume.clip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.clip_map

#check GrowthVolume.select
/-- info: 'GrowthVolume.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.select

#check GrowthVolume.opposite
/-- info: 'GrowthVolume.opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.opposite

#check GrowthVolume.tests_eval
/-- info: 'GrowthVolume.tests_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.tests_eval

#check GrowthVolume.relative
/-- info: 'GrowthVolume.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.relative

#check GrowthVolume.drop
/-- info: 'GrowthVolume.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolume.drop

#check SmithGauge.Hahn.dense
/-- info: 'SmithGauge.Hahn.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.dense

#check SmithGauge.Hahn.nonsquare
/-- info: 'SmithGauge.Hahn.nonsquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.nonsquare

#check SmithGauge.Hahn.two
/-- info: 'SmithGauge.Hahn.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.two

#check SmithGauge.Hahn.odd
/-- info: 'SmithGauge.Hahn.odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.odd

#check SmithGauge.Hahn.example_ne
/-- info: 'SmithGauge.Hahn.example_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.example_ne

#check SmithGauge.Hahn.no_root
/-- info: 'SmithGauge.Hahn.no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.no_root

#check SmithGauge.Hahn.strict_model
/-- info: 'SmithGauge.Hahn.strict_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.strict_model

#check SmithMixed.Flag.Bridge.Overlap.apart_if
/-- info: 'SmithMixed.Flag.Bridge.Overlap.apart_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.apart_if

#check SmithGauge.InseparableStar.minimum
/-- info: 'SmithGauge.InseparableStar.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.minimum

#check SmithGauge.InseparableStar.prepared
/-- info: 'SmithGauge.InseparableStar.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.prepared

#check SmithMixed.Flag.Bridge.Overlap.mixed_entry
/-- info: 'SmithMixed.Flag.Bridge.Overlap.mixed_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.mixed_entry

#check SmithGauge.InseparableStar.drop_iff
/-- info: 'SmithGauge.InseparableStar.drop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.drop_iff

#check SmithGauge.InseparableStar.drop_of_root
/-- info: 'SmithGauge.InseparableStar.drop_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.drop_of_root

#check SmithGauge.InseparableStar.drop_closed
/-- info: 'SmithGauge.InseparableStar.drop_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.drop_closed

#check SmithGauge.InseparableStar.cuts
/-- info: 'SmithGauge.InseparableStar.cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.cuts

#check SmithMixed.Flag.Bridge.Overlap.grid_cost
/-- info: 'SmithMixed.Flag.Bridge.Overlap.grid_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.grid_cost

#check SmithMixed.Flag.Bridge.Overlap.layer_cost
/-- info: 'SmithMixed.Flag.Bridge.Overlap.layer_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.layer_cost

#check SmithGauge.overlap_test
/-- info: 'SmithGauge.overlap_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.overlap_test

#check SmithGauge.certified_add_overlap
/-- info: 'SmithGauge.certified_add_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_overlap

#check SmithMixed.Flag.Bridge.Overlap.offset_product
/-- info: 'SmithMixed.Flag.Bridge.Overlap.offset_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.offset_product

#check SmithMixed.Flag.Bridge.Overlap.earliest
/-- info: 'SmithMixed.Flag.Bridge.Overlap.earliest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.earliest

#check SmithMixed.Flag.Bridge.Overlap.visible
/-- info: 'SmithMixed.Flag.Bridge.Overlap.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.visible

#check SmithMixed.Flag.Bridge.Overlap.mixed
/-- info: 'SmithMixed.Flag.Bridge.Overlap.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.mixed

#check SmithMixed.Flag.Bridge.Overlap.balanced
/-- info: 'SmithMixed.Flag.Bridge.Overlap.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.balanced

#check SmithGauge.InseparableStar.leaf
/-- info: 'SmithGauge.InseparableStar.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.leaf

#check SmithGauge.InseparableStar.central
/-- info: 'SmithGauge.InseparableStar.central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.central

#check SmithGauge.InseparableStar.single_iff
/-- info: 'SmithGauge.InseparableStar.single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.single_iff

#check SmithGauge.InseparableStar.single_inf
/-- info: 'SmithGauge.InseparableStar.single_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.single_inf

#check SmithGauge.InseparableStar.strict_inf
/-- info: 'SmithGauge.InseparableStar.strict_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.strict_inf

#check SmithGauge.InseparableStar.strict_price
/-- info: 'SmithGauge.InseparableStar.strict_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.strict_price

#check SmithGauge.InseparableStar.counterexample
/-- info: 'SmithGauge.InseparableStar.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.counterexample

#check SmithGauge.InseparableStar.fails
/-- info: 'SmithGauge.InseparableStar.fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.fails

#check SmithGauge.Limit.overlap_support_add
/-- info: 'SmithGauge.Limit.overlap_support_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.overlap_support_add

#check SmithGauge.Limit.overlap_tangent_add
/-- info: 'SmithGauge.Limit.overlap_tangent_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.overlap_tangent_add

#check SmithGauge.Limit.overlap_stages
/-- info: 'SmithGauge.Limit.overlap_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.overlap_stages

#check SmithGauge.Limit.overlap_support
/-- info: 'SmithGauge.Limit.overlap_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.overlap_support

#check SmithGauge.Limit.overlap_slope
/-- info: 'SmithGauge.Limit.overlap_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Limit.overlap_slope

#check SmithGauge.InseparableStar.single_price
/-- info: 'SmithGauge.InseparableStar.single_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.single_price

#check SmithGauge.InseparableStar.drop_price_iff
/-- info: 'SmithGauge.InseparableStar.drop_price_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.drop_price_iff

#check SmithGauge.InseparableStar.quadratic_stage
/-- info: 'SmithGauge.InseparableStar.quadratic_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.quadratic_stage

#check SmithGauge.InseparableStar.stages
/-- info: 'SmithGauge.InseparableStar.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.stages

#check SmithGauge.InseparableStar.explicit
/-- info: 'SmithGauge.InseparableStar.explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.explicit

#check SmithMixed.Flag.Bridge.Overlap.transfer
/-- info: 'SmithMixed.Flag.Bridge.Overlap.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Bridge.Overlap.transfer

#check SmithGauge.CommonCuts.overlap
/-- info: 'SmithGauge.CommonCuts.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.CommonCuts.overlap

#check SmithGauge.TreeIncidence.overlap_product
/-- info: 'SmithGauge.TreeIncidence.overlap_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.overlap_product

#check SmithGauge.TreeIncidence.overlap_price
/-- info: 'SmithGauge.TreeIncidence.overlap_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.overlap_price

#check GrowthLens.away
/-- info: 'GrowthLens.away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.away

#check GrowthLens.coupled
/-- info: 'GrowthLens.coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.coupled

#check GrowthLens.cross
/-- info: 'GrowthLens.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.cross

#check GrowthLens.deletion
/-- info: 'GrowthLens.deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.deletion

#check GrowthLens.discrepancy
/-- info: 'GrowthLens.discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.discrepancy

#check GrowthLens.distinct
/-- info: 'GrowthLens.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.distinct

#check GrowthLens.energy_sum
/-- info: 'GrowthLens.energy_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.energy_sum

#check GrowthLens.expand
/-- info: 'GrowthLens.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.expand

#check GrowthLens.graph
/-- info: 'GrowthLens.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.graph

#check GrowthLens.independent
/-- info: 'GrowthLens.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.independent

#check GrowthLens.leak_bound
/-- info: 'GrowthLens.leak_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.leak_bound

#check GrowthLens.margin
/-- info: 'GrowthLens.margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.margin

#check GrowthLens.matching
/-- info: 'GrowthLens.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.matching

#check GrowthLens.penalty
/-- info: 'GrowthLens.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.penalty

#check GrowthLens.proj_clip
/-- info: 'GrowthLens.proj_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.proj_clip

#check GrowthLens.responseGram_eq
/-- info: 'GrowthLens.responseGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.responseGram_eq

#check GrowthLens.rigid
/-- info: 'GrowthLens.rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.rigid

#check GrowthLens.robust
/-- info: 'GrowthLens.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.robust

#check GrowthLens.stable
/-- info: 'GrowthLens.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.stable

#check GrowthLens.tail
/-- info: 'GrowthLens.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.tail

#check GrowthLens.turn_residual
/-- info: 'GrowthLens.turn_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.turn_residual

#check GrowthLens.window
/-- info: 'GrowthLens.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLens.window

#check GrowthPartner.Test.one
/-- info: 'GrowthPartner.Test.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.Test.one

#check GrowthPartner.algorithm
/-- info: 'GrowthPartner.algorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.algorithm

#check GrowthPartner.clip
/-- info: 'GrowthPartner.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.clip

#check GrowthPartner.critical
/-- info: 'GrowthPartner.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.critical

#check GrowthPartner.family
/-- info: 'GrowthPartner.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.family

#check GrowthPartner.loss
/-- info: 'GrowthPartner.loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.loss

#check GrowthPartner.match_rank
/-- info: 'GrowthPartner.match_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.match_rank

#check GrowthPartner.minor
/-- info: 'GrowthPartner.minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.minor

#check GrowthPartner.partner
/-- info: 'GrowthPartner.partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.partner

#check GrowthPartner.pick
/-- info: 'GrowthPartner.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.pick

#check GrowthPartner.raw
/-- info: 'GrowthPartner.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.raw

#check GrowthPartner.repair
/-- info: 'GrowthPartner.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.repair

#check GrowthPartner.strong
/-- info: 'GrowthPartner.strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.strong

#check GrowthPartner.witness
/-- info: 'GrowthPartner.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPartner.witness

#check GrowthSeed.Chirp.mass
/-- info: 'GrowthSeed.Chirp.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Chirp.mass

#check GrowthSeed.Chirp.support
/-- info: 'GrowthSeed.Chirp.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Chirp.support

#check GrowthSeed.Cover.moment
/-- info: 'GrowthSeed.Cover.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Cover.moment

#check GrowthSeed.Cover.residual
/-- info: 'GrowthSeed.Cover.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Cover.residual

#check GrowthSeed.Cover.support
/-- info: 'GrowthSeed.Cover.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Cover.support

#check GrowthSeed.Cover.tail
/-- info: 'GrowthSeed.Cover.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Cover.tail

#check GrowthSeed.Exact.fixed
/-- info: 'GrowthSeed.Exact.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Exact.fixed

#check GrowthSeed.Exact.normalized
/-- info: 'GrowthSeed.Exact.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Exact.normalized

#check GrowthSeed.Exact.test
/-- info: 'GrowthSeed.Exact.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Exact.test

#check GrowthSeed.Gap.pack
/-- info: 'GrowthSeed.Gap.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Gap.pack

#check GrowthSeed.Labels.affine
/-- info: 'GrowthSeed.Labels.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Labels.affine

#check GrowthSeed.Labels.chirp
/-- info: 'GrowthSeed.Labels.chirp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Labels.chirp

#check GrowthSeed.Labels.quadratic
/-- info: 'GrowthSeed.Labels.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Labels.quadratic

#check GrowthSeed.Near.gap
/-- info: 'GrowthSeed.Near.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Near.gap

#check GrowthSeed.Near.robust
/-- info: 'GrowthSeed.Near.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.Near.robust

#check GrowthSeed.affine_pack
/-- info: 'GrowthSeed.affine_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.affine_pack

#check GrowthSeed.formula
/-- info: 'GrowthSeed.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.formula

#check GrowthSeed.row_chirps
/-- info: 'GrowthSeed.row_chirps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.row_chirps

#check GrowthSeed.uniform_support
/-- info: 'GrowthSeed.uniform_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.uniform_support

#check GrowthSeed.uniform_tail
/-- info: 'GrowthSeed.uniform_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSeed.uniform_tail

#check SmithGauge.InseparableStar.Root.W_add
/-- info: 'SmithGauge.InseparableStar.Root.W_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.W_add

#check SmithGauge.InseparableStar.Root.W_inf
/-- info: 'SmithGauge.InseparableStar.Root.W_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.W_inf

#check SmithGauge.InseparableStar.Root.W_price
/-- info: 'SmithGauge.InseparableStar.Root.W_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.W_price

#check SmithGauge.InseparableStar.Root.absorption
/-- info: 'SmithGauge.InseparableStar.Root.absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.absorption

#check SmithGauge.InseparableStar.Root.all_powers
/-- info: 'SmithGauge.InseparableStar.Root.all_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.all_powers

#check SmithGauge.InseparableStar.Root.balanced
/-- info: 'SmithGauge.InseparableStar.Root.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.balanced

#check SmithGauge.InseparableStar.Root.equal_W
/-- info: 'SmithGauge.InseparableStar.Root.equal_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.equal_W

#check SmithGauge.InseparableStar.Root.equal_power
/-- info: 'SmithGauge.InseparableStar.Root.equal_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.equal_power

#check SmithGauge.InseparableStar.Root.exact_closed
/-- info: 'SmithGauge.InseparableStar.Root.exact_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.exact_closed

#check SmithGauge.InseparableStar.Root.exact_extension
/-- info: 'SmithGauge.InseparableStar.Root.exact_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.exact_extension

#check SmithGauge.InseparableStar.Root.exact_square
/-- info: 'SmithGauge.InseparableStar.Root.exact_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.exact_square

#check SmithGauge.InseparableStar.Root.exists_fit
/-- info: 'SmithGauge.InseparableStar.Root.exists_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.exists_fit

#check SmithGauge.InseparableStar.Root.extend_add
/-- info: 'SmithGauge.InseparableStar.Root.extend_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.extend_add

#check SmithGauge.InseparableStar.Root.extension_inf
/-- info: 'SmithGauge.InseparableStar.Root.extension_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.extension_inf

#check SmithGauge.InseparableStar.Root.gibbs
/-- info: 'SmithGauge.InseparableStar.Root.gibbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.gibbs

#check SmithGauge.InseparableStar.Root.greatest
/-- info: 'SmithGauge.InseparableStar.Root.greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.greatest

#check SmithGauge.InseparableStar.Root.linked_price
/-- info: 'SmithGauge.InseparableStar.Root.linked_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.linked_price

#check SmithGauge.InseparableStar.Root.normalized
/-- info: 'SmithGauge.InseparableStar.Root.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.normalized

#check SmithGauge.InseparableStar.Root.normalized_power
/-- info: 'SmithGauge.InseparableStar.Root.normalized_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.normalized_power

#check SmithGauge.InseparableStar.Root.oblique
/-- info: 'SmithGauge.InseparableStar.Root.oblique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.oblique

#check SmithGauge.InseparableStar.Root.pair_price
/-- info: 'SmithGauge.InseparableStar.Root.pair_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.pair_price

#check SmithGauge.InseparableStar.Root.power_inf
/-- info: 'SmithGauge.InseparableStar.Root.power_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.power_inf

#check SmithGauge.InseparableStar.Root.quadratic_exact
/-- info: 'SmithGauge.InseparableStar.Root.quadratic_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.quadratic_exact

#check SmithGauge.InseparableStar.Root.ready
/-- info: 'SmithGauge.InseparableStar.Root.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.ready

#check SmithGauge.InseparableStar.Root.regularized
/-- info: 'SmithGauge.InseparableStar.Root.regularized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.regularized

#check SmithGauge.InseparableStar.Root.regularized_stages
/-- info: 'SmithGauge.InseparableStar.Root.regularized_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.regularized_stages

#check SmithGauge.InseparableStar.Root.score_max
/-- info: 'SmithGauge.InseparableStar.Root.score_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.score_max

#check SmithGauge.InseparableStar.Root.shear_pair
/-- info: 'SmithGauge.InseparableStar.Root.shear_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.shear_pair

#check SmithGauge.InseparableStar.Root.shear_val
/-- info: 'SmithGauge.InseparableStar.Root.shear_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.shear_val

#check SmithGauge.InseparableStar.Root.single_map
/-- info: 'SmithGauge.InseparableStar.Root.single_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.single_map

#check SmithGauge.InseparableStar.Root.split_add
/-- info: 'SmithGauge.InseparableStar.Root.split_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.split_add

#check SmithGauge.InseparableStar.Root.split_price
/-- info: 'SmithGauge.InseparableStar.Root.split_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.split_price

#check SmithGauge.InseparableStar.Root.split_val
/-- info: 'SmithGauge.InseparableStar.Root.split_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.split_val

#check SmithGauge.InseparableStar.Root.square_map
/-- info: 'SmithGauge.InseparableStar.Root.square_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.square_map

#check SmithGauge.InseparableStar.Root.square_price
/-- info: 'SmithGauge.InseparableStar.Root.square_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.square_price

#check SmithGauge.InseparableStar.Root.stages_inf
/-- info: 'SmithGauge.InseparableStar.Root.stages_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.stages_inf

#check SmithGauge.InseparableStar.Root.star_cost
/-- info: 'SmithGauge.InseparableStar.Root.star_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.InseparableStar.Root.star_cost

#check SmithGauge.TreeIncidence.ancilla_iso
/-- info: 'SmithGauge.TreeIncidence.ancilla_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.ancilla_iso

#check SmithGauge.TreeIncidence.assoc_price
/-- info: 'SmithGauge.TreeIncidence.assoc_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.assoc_price

#check SmithGauge.TreeIncidence.oblique_left
/-- info: 'SmithGauge.TreeIncidence.oblique_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.oblique_left

#check SmithGauge.TreeIncidence.physical_iso
/-- info: 'SmithGauge.TreeIncidence.physical_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.physical_iso

#check SmithGauge.TreeIncidence.physical_price
/-- info: 'SmithGauge.TreeIncidence.physical_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.physical_price

#check SmithGauge.TreeIncidence.swap_price
/-- info: 'SmithGauge.TreeIncidence.swap_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.swap_price

#check SmithGauge.Weak.common
/-- info: 'SmithGauge.Weak.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.common

#check SmithGauge.Weak.completion
/-- info: 'SmithGauge.Weak.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.completion

#check SmithGauge.Weak.joint
/-- info: 'SmithGauge.Weak.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.joint

#check SmithGauge.Weak.moves
/-- info: 'SmithGauge.Weak.moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.moves

#check SmithGauge.Weak.near
/-- info: 'SmithGauge.Weak.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.near

#check SmithGauge.Weak.price
/-- info: 'SmithGauge.Weak.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.price

#check SmithGauge.Weak.ranges
/-- info: 'SmithGauge.Weak.ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.ranges

#check SmithGauge.Weak.realize
/-- info: 'SmithGauge.Weak.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.realize

#check SmithGauge.Weak.weak
/-- info: 'SmithGauge.Weak.weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.weak

#check SmithGauge.Weak.weighted
/-- info: 'SmithGauge.Weak.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Weak.weighted

#check SmithGauge.Hahn.same_val
/-- info: 'SmithGauge.Hahn.same_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.same_val

#check SmithGauge.Hahn.square_param
/-- info: 'SmithGauge.Hahn.square_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.square_param

#check SmithGauge.Hahn.not_dense
/-- info: 'SmithGauge.Hahn.not_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.not_dense

#check SmithGauge.Hahn.defect
/-- info: 'SmithGauge.Hahn.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.defect

#check SmithGauge.Hahn.restored
/-- info: 'SmithGauge.Hahn.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Hahn.restored

#check GrowthFraction.packing
/-- info: 'GrowthFraction.packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.packing

#check GrowthFraction.submod
/-- info: 'GrowthFraction.submod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.submod

#check GrowthFraction.kernel
/-- info: 'GrowthFraction.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.kernel

#check GrowthFraction.capacity
/-- info: 'GrowthFraction.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.capacity

#check GrowthFraction.law
/-- info: 'GrowthFraction.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.law

#check GrowthFraction.logs
/-- info: 'GrowthFraction.logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.logs

#check GrowthFraction.exact_law
/-- info: 'GrowthFraction.exact_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.exact_law

#check GrowthFraction.certificate
/-- info: 'GrowthFraction.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.certificate

#check GrowthFraction.rectangle
/-- info: 'GrowthFraction.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.rectangle

#check GrowthFraction.subspaces
/-- info: 'GrowthFraction.subspaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFraction.subspaces

#check GrowthAnchor.Decodes.collisions
/-- info: 'GrowthAnchor.Decodes.collisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.Decodes.collisions

#check GrowthAnchor.Decodes.order
/-- info: 'GrowthAnchor.Decodes.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.Decodes.order

#check GrowthAnchor.Decodes.support
/-- info: 'GrowthAnchor.Decodes.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.Decodes.support

#check GrowthAnchor.block_rank
/-- info: 'GrowthAnchor.block_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.block_rank

#check GrowthAnchor.count
/-- info: 'GrowthAnchor.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.count

#check GrowthAnchor.moment
/-- info: 'GrowthAnchor.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.moment

#check GrowthAnchor.order
/-- info: 'GrowthAnchor.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.order

#check GrowthAnchor.rank_sum
/-- info: 'GrowthAnchor.rank_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.rank_sum

#check GrowthAnchor.resolve
/-- info: 'GrowthAnchor.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.resolve

#check GrowthAnchor.trade
/-- info: 'GrowthAnchor.trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthAnchor.trade

#check GrowthJoint.Fejer.atom
/-- info: 'GrowthJoint.Fejer.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Fejer.atom

#check GrowthJoint.Fejer.bound
/-- info: 'GrowthJoint.Fejer.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Fejer.bound

#check GrowthJoint.Fejer.flag
/-- info: 'GrowthJoint.Fejer.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Fejer.flag

#check GrowthJoint.Fejer.real_bound
/-- info: 'GrowthJoint.Fejer.real_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Fejer.real_bound

#check GrowthJoint.Three.compatible_of_model
/-- info: 'GrowthJoint.Three.compatible_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Three.compatible_of_model

#check GrowthJoint.Three.resolve
/-- info: 'GrowthJoint.Three.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Three.resolve

#check GrowthJoint.Three.triple
/-- info: 'GrowthJoint.Three.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.Three.triple

#check GrowthJoint.certificate
/-- info: 'GrowthJoint.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.certificate

#check GrowthJoint.closest
/-- info: 'GrowthJoint.closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.closest

#check GrowthJoint.cut
/-- info: 'GrowthJoint.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.cut

#check GrowthJoint.dim_comp
/-- info: 'GrowthJoint.dim_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.dim_comp

#check GrowthJoint.envelope
/-- info: 'GrowthJoint.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.envelope

#check GrowthJoint.exact_law
/-- info: 'GrowthJoint.exact_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.exact_law

#check GrowthJoint.exchange
/-- info: 'GrowthJoint.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.exchange

#check GrowthJoint.gain_bounds
/-- info: 'GrowthJoint.gain_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.gain_bounds

#check GrowthJoint.law
/-- info: 'GrowthJoint.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.law

#check GrowthJoint.packing
/-- info: 'GrowthJoint.packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.packing

#check GrowthJoint.price_bounds
/-- info: 'GrowthJoint.price_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.price_bounds

#check GrowthJoint.subspaces
/-- info: 'GrowthJoint.subspaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthJoint.subspaces

#check GrowthMask.Decodes.compressed
/-- info: 'GrowthMask.Decodes.compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Decodes.compressed

#check GrowthMask.Decodes.order
/-- info: 'GrowthMask.Decodes.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Decodes.order

#check GrowthMask.Decodes.sparse
/-- info: 'GrowthMask.Decodes.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Decodes.sparse

#check GrowthMask.PairGap.bound
/-- info: 'GrowthMask.PairGap.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.PairGap.bound

#check GrowthMask.PairNear.bound
/-- info: 'GrowthMask.PairNear.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.PairNear.bound

#check GrowthMask.PairNear.order
/-- info: 'GrowthMask.PairNear.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.PairNear.order

#check GrowthMask.Products.unique
/-- info: 'GrowthMask.Products.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Products.unique

#check GrowthMask.Separates.anchor
/-- info: 'GrowthMask.Separates.anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Separates.anchor

#check GrowthMask.Separates.energy
/-- info: 'GrowthMask.Separates.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Separates.energy

#check GrowthMask.Separates.min
/-- info: 'GrowthMask.Separates.min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Separates.min

#check GrowthMask.Separates.profile
/-- info: 'GrowthMask.Separates.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Separates.profile

#check GrowthMask.Unique.order
/-- info: 'GrowthMask.Unique.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.Unique.order

#check GrowthMask.any_gap_order
/-- info: 'GrowthMask.any_gap_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.any_gap_order

#check GrowthMask.any_mask
/-- info: 'GrowthMask.any_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.any_mask

#check GrowthMask.distinguish
/-- info: 'GrowthMask.distinguish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.distinguish

#check GrowthMask.exact
/-- info: 'GrowthMask.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.exact

#check GrowthMask.exact_order
/-- info: 'GrowthMask.exact_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.exact_order

#check GrowthMask.monomial
/-- info: 'GrowthMask.monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.monomial

#check GrowthMask.polynomial
/-- info: 'GrowthMask.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.polynomial

#check GrowthMask.robust
/-- info: 'GrowthMask.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.robust

#check GrowthMask.robust_order
/-- info: 'GrowthMask.robust_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.robust_order

#check GrowthMask.widths
/-- info: 'GrowthMask.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMask.widths

#check GrowthSigned.both
/-- info: 'GrowthSigned.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSigned.both

#check GrowthSigned.bounds
/-- info: 'GrowthSigned.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSigned.bounds

#check GrowthSigned.cover
/-- info: 'GrowthSigned.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSigned.cover

#check GrowthSigned.full
/-- info: 'GrowthSigned.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSigned.full

#check GrowthSigned.projection
/-- info: 'GrowthSigned.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSigned.projection

#check SmithGauge.Descent.Recipe.bound
/-- info: 'SmithGauge.Descent.Recipe.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.Recipe.bound

#check SmithGauge.Descent.Recipe.compare
/-- info: 'SmithGauge.Descent.Recipe.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.Recipe.compare

#check SmithGauge.Descent.Recipe.project
/-- info: 'SmithGauge.Descent.Recipe.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.Recipe.project

#check SmithGauge.Descent.Recipe.regularized_eq
/-- info: 'SmithGauge.Descent.Recipe.regularized_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.Recipe.regularized_eq

#check SmithGauge.Descent.Recipe.site_le
/-- info: 'SmithGauge.Descent.Recipe.site_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.Recipe.site_le

#check SmithGauge.Descent.all_iff
/-- info: 'SmithGauge.Descent.all_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.all_iff

#check SmithGauge.Descent.bounded
/-- info: 'SmithGauge.Descent.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.bounded

#check SmithGauge.Descent.coeffProj_le
/-- info: 'SmithGauge.Descent.coeffProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.coeffProj_le

#check SmithGauge.Descent.complete
/-- info: 'SmithGauge.Descent.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.complete

#check SmithGauge.Descent.contractive
/-- info: 'SmithGauge.Descent.contractive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.contractive

#check SmithGauge.Descent.first
/-- info: 'SmithGauge.Descent.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.first

#check SmithGauge.Descent.homogeneous
/-- info: 'SmithGauge.Descent.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.homogeneous

#check SmithGauge.Descent.integral_bound
/-- info: 'SmithGauge.Descent.integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.integral_bound

#check SmithGauge.Descent.integral_price
/-- info: 'SmithGauge.Descent.integral_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.integral_price

#check SmithGauge.Descent.interpolate
/-- info: 'SmithGauge.Descent.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.interpolate

#check SmithGauge.Descent.limit
/-- info: 'SmithGauge.Descent.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.limit

#check SmithGauge.Descent.multiple
/-- info: 'SmithGauge.Descent.multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.multiple

#check SmithGauge.Descent.node_bound
/-- info: 'SmithGauge.Descent.node_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.node_bound

#check SmithGauge.Descent.nodes
/-- info: 'SmithGauge.Descent.nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.nodes

#check SmithGauge.Descent.ofBasis
/-- info: 'SmithGauge.Descent.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.ofBasis

#check SmithGauge.Descent.ofBasis_tax
/-- info: 'SmithGauge.Descent.ofBasis_tax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.ofBasis_tax

#check SmithGauge.Descent.ofNodes
/-- info: 'SmithGauge.Descent.ofNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.ofNodes

#check SmithGauge.Descent.product_le
/-- info: 'SmithGauge.Descent.product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.product_le

#check SmithGauge.Descent.regularized_eq
/-- info: 'SmithGauge.Descent.regularized_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.regularized_eq

#check SmithGauge.Descent.regularized_le
/-- info: 'SmithGauge.Descent.regularized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.regularized_le

#check SmithGauge.Descent.regularized_map_le
/-- info: 'SmithGauge.Descent.regularized_map_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.regularized_map_le

#check SmithGauge.Descent.residue_bound
/-- info: 'SmithGauge.Descent.residue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.residue_bound

#check SmithGauge.Descent.scalar_le
/-- info: 'SmithGauge.Descent.scalar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.scalar_le

#check SmithGauge.Descent.strict_drop
/-- info: 'SmithGauge.Descent.strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.strict_drop

#check SmithGauge.Descent.subadd
/-- info: 'SmithGauge.Descent.subadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.subadd

#check SmithGauge.Descent.unpack
/-- info: 'SmithGauge.Descent.unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.unpack

#check SmithGauge.Descent.witness
/-- info: 'SmithGauge.Descent.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Descent.witness

#check SmithGauge.Square.add
/-- info: 'SmithGauge.Square.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.add

#check SmithGauge.Square.algebraic
/-- info: 'SmithGauge.Square.algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.algebraic

#check SmithGauge.Square.all_fields
/-- info: 'SmithGauge.Square.all_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.all_fields

#check SmithGauge.Square.at_most
/-- info: 'SmithGauge.Square.at_most' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.at_most

#check SmithGauge.Square.base_change
/-- info: 'SmithGauge.Square.base_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.base_change

#check SmithGauge.Square.closure
/-- info: 'SmithGauge.Square.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.closure

#check SmithGauge.Square.commute
/-- info: 'SmithGauge.Square.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.commute

#check SmithGauge.Square.completion_eq
/-- info: 'SmithGauge.Square.completion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.completion_eq

#check SmithGauge.Square.degree
/-- info: 'SmithGauge.Square.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.degree

#check SmithGauge.Square.dense_add
/-- info: 'SmithGauge.Square.dense_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.dense_add

#check SmithGauge.Square.detected
/-- info: 'SmithGauge.Square.detected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.detected

#check SmithGauge.Square.finite
/-- info: 'SmithGauge.Square.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.finite

#check SmithGauge.Square.finite_regular
/-- info: 'SmithGauge.Square.finite_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.finite_regular

#check SmithGauge.Square.geometric
/-- info: 'SmithGauge.Square.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.geometric

#check SmithGauge.Square.grouped
/-- info: 'SmithGauge.Square.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.grouped

#check SmithGauge.Square.image
/-- info: 'SmithGauge.Square.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.image

#check SmithGauge.Square.lift_eta
/-- info: 'SmithGauge.Square.lift_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.lift_eta

#check SmithGauge.Square.narrow
/-- info: 'SmithGauge.Square.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.narrow

#check SmithGauge.Square.no_gap
/-- info: 'SmithGauge.Square.no_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.no_gap

#check SmithGauge.Square.overlap
/-- info: 'SmithGauge.Square.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.overlap

#check SmithGauge.Square.thin
/-- info: 'SmithGauge.Square.thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.thin

#check SmithGauge.Square.transfer
/-- info: 'SmithGauge.Square.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.transfer

#check SmithGauge.Square.trap
/-- info: 'SmithGauge.Square.trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.trap

#check SmithGauge.Square.trivial_value
/-- info: 'SmithGauge.Square.trivial_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.trivial_value

#check SmithGauge.Square.unchanged
/-- info: 'SmithGauge.Square.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.unchanged

#check SmithGauge.Square.uniform
/-- info: 'SmithGauge.Square.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.uniform

#check SmithGauge.Square.value
/-- info: 'SmithGauge.Square.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.value

#check SmithGauge.Square.zero
/-- info: 'SmithGauge.Square.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.Square.zero

#check GrowthFilter.barrier
/-- info: 'GrowthFilter.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.barrier

#check GrowthFilter.basis
/-- info: 'GrowthFilter.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.basis

#check GrowthFilter.best
/-- info: 'GrowthFilter.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.best

#check GrowthFilter.closed_mix
/-- info: 'GrowthFilter.closed_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.closed_mix

#check GrowthFilter.combine
/-- info: 'GrowthFilter.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.combine

#check GrowthFilter.controls
/-- info: 'GrowthFilter.controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.controls

#check GrowthFilter.coordinates
/-- info: 'GrowthFilter.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.coordinates

#check GrowthFilter.cover
/-- info: 'GrowthFilter.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.cover

#check GrowthFilter.dimension
/-- info: 'GrowthFilter.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.dimension

#check GrowthFilter.exceptional
/-- info: 'GrowthFilter.exceptional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.exceptional

#check GrowthFilter.excess
/-- info: 'GrowthFilter.excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.excess

#check GrowthFilter.family_mix
/-- info: 'GrowthFilter.family_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.family_mix

#check GrowthFilter.idle
/-- info: 'GrowthFilter.idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.idle

#check GrowthFilter.increase
/-- info: 'GrowthFilter.increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.increase

#check GrowthFilter.leg
/-- info: 'GrowthFilter.leg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.leg

#check GrowthFilter.lower
/-- info: 'GrowthFilter.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.lower

#check GrowthFilter.middle
/-- info: 'GrowthFilter.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.middle

#check GrowthFilter.near
/-- info: 'GrowthFilter.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.near

#check GrowthFilter.nonneg
/-- info: 'GrowthFilter.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.nonneg

#check GrowthFilter.obstruction
/-- info: 'GrowthFilter.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.obstruction

#check GrowthFilter.original
/-- info: 'GrowthFilter.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.original

#check GrowthFilter.penalty
/-- info: 'GrowthFilter.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.penalty

#check GrowthFilter.preserves
/-- info: 'GrowthFilter.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.preserves

#check GrowthFilter.proximity
/-- info: 'GrowthFilter.proximity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.proximity

#check GrowthFilter.ranks
/-- info: 'GrowthFilter.ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.ranks

#check GrowthFilter.response
/-- info: 'GrowthFilter.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.response

#check GrowthFilter.size
/-- info: 'GrowthFilter.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.size

#check GrowthFilter.slope
/-- info: 'GrowthFilter.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.slope

#check GrowthFilter.spectral
/-- info: 'GrowthFilter.spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.spectral

#check GrowthFilter.unit_norm
/-- info: 'GrowthFilter.unit_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.unit_norm

#check GrowthFilter.universal
/-- info: 'GrowthFilter.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.universal

#check GrowthFilter.variational
/-- info: 'GrowthFilter.variational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.variational

#check GrowthFilter.volume
/-- info: 'GrowthFilter.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.volume

#check GrowthFilter.weighted
/-- info: 'GrowthFilter.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFilter.weighted

#check GrowthPulse.Decoder.aggregate
/-- info: 'GrowthPulse.Decoder.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.aggregate

#check GrowthPulse.Decoder.bound
/-- info: 'GrowthPulse.Decoder.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.bound

#check GrowthPulse.Decoder.floor
/-- info: 'GrowthPulse.Decoder.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.floor

#check GrowthPulse.Decoder.leakage
/-- info: 'GrowthPulse.Decoder.leakage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.leakage

#check GrowthPulse.Decoder.mean
/-- info: 'GrowthPulse.Decoder.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.mean

#check GrowthPulse.Decoder.mixture
/-- info: 'GrowthPulse.Decoder.mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.mixture

#check GrowthPulse.Decoder.rank
/-- info: 'GrowthPulse.Decoder.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.rank

#check GrowthPulse.Decoder.scalar
/-- info: 'GrowthPulse.Decoder.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.scalar

#check GrowthPulse.Decoder.trace_signal
/-- info: 'GrowthPulse.Decoder.trace_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.trace_signal

#check GrowthPulse.Decoder.weighted
/-- info: 'GrowthPulse.Decoder.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.Decoder.weighted

#check GrowthPulse.aligned
/-- info: 'GrowthPulse.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.aligned

#check GrowthPulse.anchor_rank
/-- info: 'GrowthPulse.anchor_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.anchor_rank

#check GrowthPulse.bias
/-- info: 'GrowthPulse.bias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.bias

#check GrowthPulse.clean
/-- info: 'GrowthPulse.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.clean

#check GrowthPulse.collision
/-- info: 'GrowthPulse.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.collision

#check GrowthPulse.gram_bound
/-- info: 'GrowthPulse.gram_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.gram_bound

#check GrowthPulse.gram_le
/-- info: 'GrowthPulse.gram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.gram_le

#check GrowthPulse.joint
/-- info: 'GrowthPulse.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.joint

#check GrowthPulse.lower
/-- info: 'GrowthPulse.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.lower

#check GrowthPulse.mass_rank
/-- info: 'GrowthPulse.mass_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.mass_rank

#check GrowthPulse.repair
/-- info: 'GrowthPulse.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.repair

#check GrowthPulse.trace_lower
/-- info: 'GrowthPulse.trace_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPulse.trace_lower

#check GrowthTransfer.approximate
/-- info: 'GrowthTransfer.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.approximate

#check GrowthTransfer.cost_bound
/-- info: 'GrowthTransfer.cost_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.cost_bound

#check GrowthTransfer.exact_map
/-- info: 'GrowthTransfer.exact_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.exact_map

#check GrowthTransfer.filters
/-- info: 'GrowthTransfer.filters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.filters

#check GrowthTransfer.frob
/-- info: 'GrowthTransfer.frob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.frob

#check GrowthTransfer.inclusion
/-- info: 'GrowthTransfer.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.inclusion

#check GrowthTransfer.joint_cover
/-- info: 'GrowthTransfer.joint_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.joint_cover

#check GrowthTransfer.span
/-- info: 'GrowthTransfer.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.span

#check GrowthTransfer.triple
/-- info: 'GrowthTransfer.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.triple

#check GrowthTransfer.tuned_bound
/-- info: 'GrowthTransfer.tuned_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.tuned_bound

#check GrowthTriple.Orth.energy
/-- info: 'GrowthTriple.Orth.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.Orth.energy

#check GrowthTriple.Orth.row
/-- info: 'GrowthTriple.Orth.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.Orth.row

#check GrowthTriple.adapted
/-- info: 'GrowthTriple.adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.adapted

#check GrowthTriple.aug_adapted
/-- info: 'GrowthTriple.aug_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.aug_adapted

#check GrowthTriple.aug_common
/-- info: 'GrowthTriple.aug_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.aug_common

#check GrowthTriple.aug_rank
/-- info: 'GrowthTriple.aug_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.aug_rank

#check GrowthTriple.balanced
/-- info: 'GrowthTriple.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.balanced

#check GrowthTriple.build
/-- info: 'GrowthTriple.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.build

#check GrowthTriple.certificate
/-- info: 'GrowthTriple.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.certificate

#check GrowthTriple.common
/-- info: 'GrowthTriple.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.common

#check GrowthTriple.dominate
/-- info: 'GrowthTriple.dominate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.dominate

#check GrowthTriple.dominatePoint
/-- info: 'GrowthTriple.dominatePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.dominatePoint

#check GrowthTriple.dual
/-- info: 'GrowthTriple.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.dual

#check GrowthTriple.energyBound
/-- info: 'GrowthTriple.energyBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.energyBound

#check GrowthTriple.extra_phase
/-- info: 'GrowthTriple.extra_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.extra_phase

#check GrowthTriple.full_all
/-- info: 'GrowthTriple.full_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.full_all

#check GrowthTriple.invariant
/-- info: 'GrowthTriple.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.invariant

#check GrowthTriple.model
/-- info: 'GrowthTriple.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.model

#check GrowthTriple.obstruction
/-- info: 'GrowthTriple.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.obstruction

#check GrowthTriple.optimize
/-- info: 'GrowthTriple.optimize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.optimize

#check GrowthTriple.pairing
/-- info: 'GrowthTriple.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.pairing

#check GrowthTriple.phase
/-- info: 'GrowthTriple.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.phase

#check GrowthTriple.positive
/-- info: 'GrowthTriple.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.positive

#check GrowthTriple.projector
/-- info: 'GrowthTriple.projector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.projector

#check GrowthTriple.quadratic
/-- info: 'GrowthTriple.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.quadratic

#check GrowthTriple.rank
/-- info: 'GrowthTriple.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.rank

#check GrowthTriple.robust
/-- info: 'GrowthTriple.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.robust

#check GrowthTriple.rotated
/-- info: 'GrowthTriple.rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.rotated

#check GrowthTriple.sharp_cover
/-- info: 'GrowthTriple.sharp_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.sharp_cover

#check GrowthTriple.step
/-- info: 'GrowthTriple.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.step

#check GrowthTriple.target_row
/-- info: 'GrowthTriple.target_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.target_row

#check GrowthTriple.tuned
/-- info: 'GrowthTriple.tuned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.tuned

#check GrowthTriple.tuned_common
/-- info: 'GrowthTriple.tuned_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.tuned_common

#check SmithGauge.TreeIncidence.binary_left
/-- info: 'SmithGauge.TreeIncidence.binary_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.binary_left

#check SmithGauge.TreeIncidence.binary_regular
/-- info: 'SmithGauge.TreeIncidence.binary_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.binary_regular

#check SmithGauge.binary_site
/-- info: 'SmithGauge.binary_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.binary_site

#check SmithGauge.binary_test
/-- info: 'SmithGauge.binary_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.binary_test

#check SmithGauge.certified_add_binary
/-- info: 'SmithGauge.certified_add_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_binary

#check SmithMixed.Flag.Joint.Branch.binary
/-- info: 'SmithMixed.Flag.Joint.Branch.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.binary

#check SmithMixed.Flag.Joint.Branch.concentrate
/-- info: 'SmithMixed.Flag.Joint.Branch.concentrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.concentrate

#check SmithMixed.Flag.Joint.Branch.crown
/-- info: 'SmithMixed.Flag.Joint.Branch.crown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.crown

#check SmithMixed.Flag.Joint.Branch.exposed
/-- info: 'SmithMixed.Flag.Joint.Branch.exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.exposed

#check SmithMixed.Flag.Joint.Branch.factor
/-- info: 'SmithMixed.Flag.Joint.Branch.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.factor

#check SmithMixed.Flag.Joint.Branch.finish
/-- info: 'SmithMixed.Flag.Joint.Branch.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.finish

#check SmithMixed.Flag.Joint.Branch.flat_product
/-- info: 'SmithMixed.Flag.Joint.Branch.flat_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.flat_product

#check SmithMixed.Flag.Joint.Branch.force
/-- info: 'SmithMixed.Flag.Joint.Branch.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.force

#check SmithMixed.Flag.Joint.Branch.generic
/-- info: 'SmithMixed.Flag.Joint.Branch.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.generic

#check SmithMixed.Flag.Joint.Branch.minor_rich
/-- info: 'SmithMixed.Flag.Joint.Branch.minor_rich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.minor_rich

#check SmithMixed.Flag.Joint.Branch.mixed
/-- info: 'SmithMixed.Flag.Joint.Branch.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.mixed

#check SmithMixed.Flag.Joint.Branch.move_factor
/-- info: 'SmithMixed.Flag.Joint.Branch.move_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.move_factor

#check SmithMixed.Flag.Joint.Branch.pull_iff
/-- info: 'SmithMixed.Flag.Joint.Branch.pull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.pull_iff

#check SmithMixed.Flag.Joint.Branch.rich_product
/-- info: 'SmithMixed.Flag.Joint.Branch.rich_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.rich_product

#check SmithMixed.Flag.Joint.Branch.singleton
/-- info: 'SmithMixed.Flag.Joint.Branch.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.singleton

#check SmithMixed.Flag.Joint.Branch.singular
/-- info: 'SmithMixed.Flag.Joint.Branch.singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.singular

#check SmithMixed.Flag.Joint.Branch.thin
/-- info: 'SmithMixed.Flag.Joint.Branch.thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.thin

#check SmithMixed.Flag.Joint.Branch.transport
/-- info: 'SmithMixed.Flag.Joint.Branch.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Branch.transport

#check GrowthSaturation.attained
/-- info: 'GrowthSaturation.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.attained

#check GrowthSaturation.ceiling
/-- info: 'GrowthSaturation.ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.ceiling

#check GrowthSaturation.difference
/-- info: 'GrowthSaturation.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.difference

#check GrowthSaturation.doubled
/-- info: 'GrowthSaturation.doubled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.doubled

#check GrowthSaturation.error_sum
/-- info: 'GrowthSaturation.error_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.error_sum

#check GrowthSaturation.high
/-- info: 'GrowthSaturation.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.high

#check GrowthSaturation.relative
/-- info: 'GrowthSaturation.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.relative

#check GrowthSaturation.uniform
/-- info: 'GrowthSaturation.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.uniform

#check GrowthSaturation.upper
/-- info: 'GrowthSaturation.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.upper

#check GrowthSaturation.value
/-- info: 'GrowthSaturation.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.value

#check GrowthSaturation.width
/-- info: 'GrowthSaturation.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSaturation.width

#check GrowthTransfer.large_bound
/-- info: 'GrowthTransfer.large_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTransfer.large_bound

#check GrowthTriple.large
/-- info: 'GrowthTriple.large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthTriple.large

#check GrowthChannel.bounded
/-- info: 'GrowthChannel.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.bounded

#check GrowthChannel.contracted
/-- info: 'GrowthChannel.contracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.contracted

#check GrowthChannel.cost
/-- info: 'GrowthChannel.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.cost

#check GrowthChannel.last
/-- info: 'GrowthChannel.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.last

#check GrowthChannel.middle
/-- info: 'GrowthChannel.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.middle

#check GrowthChannel.paid
/-- info: 'GrowthChannel.paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.paid

#check GrowthChannel.pieces
/-- info: 'GrowthChannel.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.pieces

#check GrowthChannel.project
/-- info: 'GrowthChannel.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.project

#check GrowthChannel.shared
/-- info: 'GrowthChannel.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.shared

#check GrowthChannel.sized
/-- info: 'GrowthChannel.sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.sized

#check GrowthChannel.weighted
/-- info: 'GrowthChannel.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthChannel.weighted

#check GrowthFusion.Filter.Harm.band
/-- info: 'GrowthFusion.Filter.Harm.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Harm.band

#check GrowthFusion.Filter.Harm.tent
/-- info: 'GrowthFusion.Filter.Harm.tent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Harm.tent

#check GrowthFusion.Filter.Latin.barrier
/-- info: 'GrowthFusion.Filter.Latin.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Latin.barrier

#check GrowthFusion.Filter.Latin.failure
/-- info: 'GrowthFusion.Filter.Latin.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Latin.failure

#check GrowthFusion.Filter.Latin.group
/-- info: 'GrowthFusion.Filter.Latin.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Latin.group

#check GrowthFusion.Filter.Latin.test
/-- info: 'GrowthFusion.Filter.Latin.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.Latin.test

#check GrowthFusion.Filter.attenuated
/-- info: 'GrowthFusion.Filter.attenuated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.attenuated

#check GrowthFusion.Filter.average
/-- info: 'GrowthFusion.Filter.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.average

#check GrowthFusion.Filter.basic
/-- info: 'GrowthFusion.Filter.basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.basic

#check GrowthFusion.Filter.block
/-- info: 'GrowthFusion.Filter.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.block

#check GrowthFusion.Filter.by_replacement
/-- info: 'GrowthFusion.Filter.by_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.by_replacement

#check GrowthFusion.Filter.cap
/-- info: 'GrowthFusion.Filter.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.cap

#check GrowthFusion.Filter.combined
/-- info: 'GrowthFusion.Filter.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.combined

#check GrowthFusion.Filter.decomposition
/-- info: 'GrowthFusion.Filter.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.decomposition

#check GrowthFusion.Filter.discounted
/-- info: 'GrowthFusion.Filter.discounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.discounted

#check GrowthFusion.Filter.distances
/-- info: 'GrowthFusion.Filter.distances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.distances

#check GrowthFusion.Filter.geometric
/-- info: 'GrowthFusion.Filter.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.geometric

#check GrowthFusion.Filter.grouped
/-- info: 'GrowthFusion.Filter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.grouped

#check GrowthFusion.Filter.interpolate
/-- info: 'GrowthFusion.Filter.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.interpolate

#check GrowthFusion.Filter.joint
/-- info: 'GrowthFusion.Filter.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.joint

#check GrowthFusion.Filter.obstruction
/-- info: 'GrowthFusion.Filter.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.obstruction

#check GrowthFusion.Filter.pack_dual
/-- info: 'GrowthFusion.Filter.pack_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.pack_dual

#check GrowthFusion.Filter.paid
/-- info: 'GrowthFusion.Filter.paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.paid

#check GrowthFusion.Filter.radius_phase
/-- info: 'GrowthFusion.Filter.radius_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.radius_phase

#check GrowthFusion.Filter.ramp
/-- info: 'GrowthFusion.Filter.ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.ramp

#check GrowthFusion.Filter.recomposed
/-- info: 'GrowthFusion.Filter.recomposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.recomposed

#check GrowthFusion.Filter.replacement
/-- info: 'GrowthFusion.Filter.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.replacement

#check GrowthFusion.Filter.series
/-- info: 'GrowthFusion.Filter.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.series

#check GrowthFusion.Filter.termwise
/-- info: 'GrowthFusion.Filter.termwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.termwise

#check GrowthFusion.Filter.tilted
/-- info: 'GrowthFusion.Filter.tilted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.tilted

#check GrowthFusion.Filter.universal
/-- info: 'GrowthFusion.Filter.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthFusion.Filter.universal

#check GrowthSignal.OpenAI.circle
/-- info: 'GrowthSignal.OpenAI.circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.OpenAI.circle

#check GrowthSignal.OpenAI.expanded
/-- info: 'GrowthSignal.OpenAI.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.OpenAI.expanded

#check GrowthSignal.OpenAI.identity
/-- info: 'GrowthSignal.OpenAI.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.OpenAI.identity

#check GrowthSignal.OpenAI.outer
/-- info: 'GrowthSignal.OpenAI.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.OpenAI.outer

#check GrowthSignal.OpenAI.pair_modulus
/-- info: 'GrowthSignal.OpenAI.pair_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.OpenAI.pair_modulus

#check GrowthSignal.altered
/-- info: 'GrowthSignal.altered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.altered

#check GrowthSignal.cover
/-- info: 'GrowthSignal.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.cover

#check GrowthSignal.cut
/-- info: 'GrowthSignal.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.cut

#check GrowthSignal.deletion
/-- info: 'GrowthSignal.deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.deletion

#check GrowthSignal.matrix
/-- info: 'GrowthSignal.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.matrix

#check GrowthSignal.rank_bound
/-- info: 'GrowthSignal.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.rank_bound

#check GrowthSignal.robust
/-- info: 'GrowthSignal.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.robust

#check GrowthSignal.score_bound
/-- info: 'GrowthSignal.score_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.score_bound

#check GrowthSignal.score_rank
/-- info: 'GrowthSignal.score_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.score_rank

#check GrowthSignal.shared
/-- info: 'GrowthSignal.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.shared

#check GrowthSignal.smooth_score
/-- info: 'GrowthSignal.smooth_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.smooth_score

#check GrowthSignal.tail
/-- info: 'GrowthSignal.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.tail

#check GrowthSignal.triple
/-- info: 'GrowthSignal.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.triple

#check GrowthSignal.types
/-- info: 'GrowthSignal.types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSignal.types

#check GrowthVolumeLaw.RealInput.multiplicative
/-- info: 'GrowthVolumeLaw.RealInput.multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.RealInput.multiplicative

#check GrowthVolumeLaw.RealInput.total
/-- info: 'GrowthVolumeLaw.RealInput.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.RealInput.total

#check GrowthVolumeLaw.RealInput.transfer
/-- info: 'GrowthVolumeLaw.RealInput.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.RealInput.transfer

#check GrowthVolumeLaw.entropy_floor
/-- info: 'GrowthVolumeLaw.entropy_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.entropy_floor

#check GrowthVolumeLaw.exact_witness
/-- info: 'GrowthVolumeLaw.exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.exact_witness

#check GrowthVolumeLaw.inequality
/-- info: 'GrowthVolumeLaw.inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.inequality

#check GrowthVolumeLaw.leg
/-- info: 'GrowthVolumeLaw.leg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.leg

#check GrowthVolumeLaw.lower
/-- info: 'GrowthVolumeLaw.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.lower

#check GrowthVolumeLaw.multiplicative
/-- info: 'GrowthVolumeLaw.multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.multiplicative

#check GrowthVolumeLaw.nonnegative
/-- info: 'GrowthVolumeLaw.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.nonnegative

#check GrowthVolumeLaw.normalized
/-- info: 'GrowthVolumeLaw.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.normalized

#check GrowthVolumeLaw.positive
/-- info: 'GrowthVolumeLaw.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.positive

#check GrowthVolumeLaw.response
/-- info: 'GrowthVolumeLaw.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.response

#check GrowthVolumeLaw.support
/-- info: 'GrowthVolumeLaw.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.support

#check GrowthVolumeLaw.total
/-- info: 'GrowthVolumeLaw.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.total

#check GrowthVolumeLaw.trace
/-- info: 'GrowthVolumeLaw.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.trace

#check GrowthVolumeLaw.tradeoff
/-- info: 'GrowthVolumeLaw.tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.tradeoff

#check GrowthVolumeLaw.volumes
/-- info: 'GrowthVolumeLaw.volumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.volumes

#check GrowthVolumeLaw.whiten
/-- info: 'GrowthVolumeLaw.whiten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthVolumeLaw.whiten

#check SmithGauge.TreeIncidence.bias_left
/-- info: 'SmithGauge.TreeIncidence.bias_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.bias_left

#check SmithGauge.TreeIncidence.bias_regular
/-- info: 'SmithGauge.TreeIncidence.bias_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.bias_regular

#check SmithGauge.TreeIncidence.test_left
/-- info: 'SmithGauge.TreeIncidence.test_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.test_left

#check SmithGauge.TreeIncidence.test_regular
/-- info: 'SmithGauge.TreeIncidence.test_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.test_regular

#check SmithGauge.bias_test
/-- info: 'SmithGauge.bias_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.bias_test

#check SmithGauge.biased_binary_all
/-- info: 'SmithGauge.biased_binary_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.biased_binary_all

#check SmithGauge.biased_binary_site
/-- info: 'SmithGauge.biased_binary_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.biased_binary_site

#check SmithGauge.certified_add_bias
/-- info: 'SmithGauge.certified_add_bias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_bias

#check SmithGauge.flat_site
/-- info: 'SmithGauge.flat_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.flat_site

#check SmithGauge.one_bias_site
/-- info: 'SmithGauge.one_bias_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.one_bias_site

#check SmithGauge.projected_site
/-- info: 'SmithGauge.projected_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.projected_site

#check SmithGauge.slices_site
/-- info: 'SmithGauge.slices_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.slices_site

#check SmithMixed.Flag.Joint.Biased.best_row
/-- info: 'SmithMixed.Flag.Joint.Biased.best_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.best_row

#check SmithMixed.Flag.Joint.Biased.binary
/-- info: 'SmithMixed.Flag.Joint.Biased.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.binary

#check SmithMixed.Flag.Joint.Biased.binary_all
/-- info: 'SmithMixed.Flag.Joint.Biased.binary_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.binary_all

#check SmithMixed.Flag.Joint.Biased.chart
/-- info: 'SmithMixed.Flag.Joint.Biased.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.chart

#check SmithMixed.Flag.Joint.Biased.collapse
/-- info: 'SmithMixed.Flag.Joint.Biased.collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.collapse

#check SmithMixed.Flag.Joint.Biased.copy
/-- info: 'SmithMixed.Flag.Joint.Biased.copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.copy

#check SmithMixed.Flag.Joint.Biased.cross_leading
/-- info: 'SmithMixed.Flag.Joint.Biased.cross_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.cross_leading

#check SmithMixed.Flag.Joint.Biased.diagonal
/-- info: 'SmithMixed.Flag.Joint.Biased.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.diagonal

#check SmithMixed.Flag.Joint.Biased.either_law
/-- info: 'SmithMixed.Flag.Joint.Biased.either_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.either_law

#check SmithMixed.Flag.Joint.Biased.flat_all
/-- info: 'SmithMixed.Flag.Joint.Biased.flat_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.flat_all

#check SmithMixed.Flag.Joint.Biased.flat_product
/-- info: 'SmithMixed.Flag.Joint.Biased.flat_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.flat_product

#check SmithMixed.Flag.Joint.Biased.flat_reuse
/-- info: 'SmithMixed.Flag.Joint.Biased.flat_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.flat_reuse

#check SmithMixed.Flag.Joint.Biased.general_position
/-- info: 'SmithMixed.Flag.Joint.Biased.general_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.general_position

#check SmithMixed.Flag.Joint.Biased.mixture
/-- info: 'SmithMixed.Flag.Joint.Biased.mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.mixture

#check SmithMixed.Flag.Joint.Biased.move
/-- info: 'SmithMixed.Flag.Joint.Biased.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.move

#check SmithMixed.Flag.Joint.Biased.normal
/-- info: 'SmithMixed.Flag.Joint.Biased.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.normal

#check SmithMixed.Flag.Joint.Biased.pool_stable
/-- info: 'SmithMixed.Flag.Joint.Biased.pool_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.pool_stable

#check SmithMixed.Flag.Joint.Biased.product
/-- info: 'SmithMixed.Flag.Joint.Biased.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.product

#check SmithMixed.Flag.Joint.Biased.projected_product
/-- info: 'SmithMixed.Flag.Joint.Biased.projected_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.projected_product

#check SmithMixed.Flag.Joint.Biased.reply_act
/-- info: 'SmithMixed.Flag.Joint.Biased.reply_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.reply_act

#check SmithMixed.Flag.Joint.Biased.response_adapted
/-- info: 'SmithMixed.Flag.Joint.Biased.response_adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.response_adapted

#check SmithMixed.Flag.Joint.Biased.reuse_product
/-- info: 'SmithMixed.Flag.Joint.Biased.reuse_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.reuse_product

#check SmithMixed.Flag.Joint.Biased.rich
/-- info: 'SmithMixed.Flag.Joint.Biased.rich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.rich

#check SmithMixed.Flag.Joint.Biased.test_section
/-- info: 'SmithMixed.Flag.Joint.Biased.test_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.test_section

#check SmithMixed.Flag.Joint.Biased.whole
/-- info: 'SmithMixed.Flag.Joint.Biased.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.whole

#check SmithMixed.Flag.Joint.Biased.wide
/-- info: 'SmithMixed.Flag.Joint.Biased.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Biased.wide

#check GrowthLatin.test
/-- info: 'GrowthLatin.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.test

#check GrowthLatin.distinct
/-- info: 'GrowthLatin.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.distinct

#check GrowthLatin.matched
/-- info: 'GrowthLatin.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.matched

#check GrowthLatin.group
/-- info: 'GrowthLatin.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.group

#check GrowthLatin.missing
/-- info: 'GrowthLatin.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.missing

#check GrowthLatin.barrier
/-- info: 'GrowthLatin.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.barrier

#check GrowthConditional.aggregate
/-- info: 'GrowthConditional.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.aggregate

#check GrowthConditional.consequence
/-- info: 'GrowthConditional.consequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.consequence

#check GrowthConditional.cost_bound
/-- info: 'GrowthConditional.cost_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.cost_bound

#check GrowthConditional.info
/-- info: 'GrowthConditional.info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.info

#check GrowthConditional.lengths
/-- info: 'GrowthConditional.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.lengths

#check GrowthConditional.lift
/-- info: 'GrowthConditional.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.lift

#check GrowthConditional.one_wire
/-- info: 'GrowthConditional.one_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.one_wire

#check GrowthConditional.pair
/-- info: 'GrowthConditional.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.pair

#check GrowthConditional.prices
/-- info: 'GrowthConditional.prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.prices

#check GrowthConditional.single
/-- info: 'GrowthConditional.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.single

#check GrowthConditional.sizes
/-- info: 'GrowthConditional.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.sizes

#check GrowthConditional.test
/-- info: 'GrowthConditional.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.test

#check GrowthConditional.totals
/-- info: 'GrowthConditional.totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.totals

#check GrowthConditional.trade
/-- info: 'GrowthConditional.trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.trade

#check GrowthConditional.two_wires
/-- info: 'GrowthConditional.two_wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthConditional.two_wires

#check GrowthLatin.necessary
/-- info: 'GrowthLatin.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.necessary

#check GrowthLatin.rejection
/-- info: 'GrowthLatin.rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthLatin.rejection

#check GrowthPacking.all_group
/-- info: 'GrowthPacking.all_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.all_group

#check GrowthPacking.binomial
/-- info: 'GrowthPacking.binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.binomial

#check GrowthPacking.branch
/-- info: 'GrowthPacking.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.branch

#check GrowthPacking.branch_bound
/-- info: 'GrowthPacking.branch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.branch_bound

#check GrowthPacking.cancel
/-- info: 'GrowthPacking.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.cancel

#check GrowthPacking.complement
/-- info: 'GrowthPacking.complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.complement

#check GrowthPacking.cost
/-- info: 'GrowthPacking.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.cost

#check GrowthPacking.dense
/-- info: 'GrowthPacking.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.dense

#check GrowthPacking.dense_price
/-- info: 'GrowthPacking.dense_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.dense_price

#check GrowthPacking.exponential
/-- info: 'GrowthPacking.exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.exponential

#check GrowthPacking.exterior
/-- info: 'GrowthPacking.exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.exterior

#check GrowthPacking.magnitude
/-- info: 'GrowthPacking.magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.magnitude

#check GrowthPacking.modest
/-- info: 'GrowthPacking.modest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.modest

#check GrowthPacking.one_term
/-- info: 'GrowthPacking.one_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.one_term

#check GrowthPacking.pooled
/-- info: 'GrowthPacking.pooled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.pooled

#check GrowthPacking.pooled_cost
/-- info: 'GrowthPacking.pooled_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.pooled_cost

#check GrowthPacking.rate
/-- info: 'GrowthPacking.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.rate

#check GrowthPacking.recover
/-- info: 'GrowthPacking.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.recover

#check GrowthPacking.recover_response
/-- info: 'GrowthPacking.recover_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.recover_response

#check GrowthPacking.signal
/-- info: 'GrowthPacking.signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.signal

#check GrowthPacking.signed
/-- info: 'GrowthPacking.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.signed

#check GrowthPacking.small_basis
/-- info: 'GrowthPacking.small_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.small_basis

#check GrowthPacking.spaced
/-- info: 'GrowthPacking.spaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.spaced

#check GrowthPacking.sparse
/-- info: 'GrowthPacking.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.sparse

#check GrowthRecord.charges
/-- info: 'GrowthRecord.charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.charges

#check GrowthRecord.discard
/-- info: 'GrowthRecord.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.discard

#check GrowthRecord.information
/-- info: 'GrowthRecord.information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.information

#check GrowthRecord.label_bound
/-- info: 'GrowthRecord.label_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.label_bound

#check GrowthRecord.marginal
/-- info: 'GrowthRecord.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.marginal

#check GrowthRecord.paired
/-- info: 'GrowthRecord.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.paired

#check GrowthRecord.positive
/-- info: 'GrowthRecord.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.positive

#check GrowthRecord.uncertainty
/-- info: 'GrowthRecord.uncertainty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthRecord.uncertainty

#check GrowthSlice.dim_left
/-- info: 'GrowthSlice.dim_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.dim_left

#check GrowthSlice.dim_right
/-- info: 'GrowthSlice.dim_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.dim_right

#check GrowthSlice.exact
/-- info: 'GrowthSlice.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.exact

#check GrowthSlice.filtered
/-- info: 'GrowthSlice.filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.filtered

#check GrowthSlice.filters
/-- info: 'GrowthSlice.filters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.filters

#check GrowthSlice.left_mul
/-- info: 'GrowthSlice.left_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.left_mul

#check GrowthSlice.lift_exact
/-- info: 'GrowthSlice.lift_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.lift_exact

#check GrowthSlice.point
/-- info: 'GrowthSlice.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.point

#check GrowthSlice.price
/-- info: 'GrowthSlice.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.price

#check GrowthSlice.prices
/-- info: 'GrowthSlice.prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.prices

#check GrowthSlice.response
/-- info: 'GrowthSlice.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.response

#check GrowthSlice.right_mul
/-- info: 'GrowthSlice.right_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.right_mul

#check GrowthSlice.universal
/-- info: 'GrowthSlice.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthSlice.universal

#check SmithGauge.TreeIncidence.skew_left
/-- info: 'SmithGauge.TreeIncidence.skew_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.skew_left

#check SmithGauge.TreeIncidence.skew_regular
/-- info: 'SmithGauge.TreeIncidence.skew_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.skew_regular

#check SmithGauge.certified_add_skew
/-- info: 'SmithGauge.certified_add_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_skew

#check SmithGauge.skew_site
/-- info: 'SmithGauge.skew_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.skew_site

#check SmithGauge.skew_test
/-- info: 'SmithGauge.skew_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.skew_test

#check SmithMixed.Flag.Joint.Skew.charge
/-- info: 'SmithMixed.Flag.Joint.Skew.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.charge

#check SmithMixed.Flag.Joint.Skew.cover
/-- info: 'SmithMixed.Flag.Joint.Skew.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.cover

#check SmithMixed.Flag.Joint.Skew.expansion
/-- info: 'SmithMixed.Flag.Joint.Skew.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.expansion

#check SmithMixed.Flag.Joint.Skew.face
/-- info: 'SmithMixed.Flag.Joint.Skew.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.face

#check SmithMixed.Flag.Joint.Skew.family
/-- info: 'SmithMixed.Flag.Joint.Skew.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.family

#check SmithMixed.Flag.Joint.Skew.fee
/-- info: 'SmithMixed.Flag.Joint.Skew.fee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.fee

#check SmithMixed.Flag.Joint.Skew.flexible
/-- info: 'SmithMixed.Flag.Joint.Skew.flexible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.flexible

#check SmithMixed.Flag.Joint.Skew.forced
/-- info: 'SmithMixed.Flag.Joint.Skew.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.forced

#check SmithMixed.Flag.Joint.Skew.high
/-- info: 'SmithMixed.Flag.Joint.Skew.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.high

#check SmithMixed.Flag.Joint.Skew.independent
/-- info: 'SmithMixed.Flag.Joint.Skew.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.independent

#check SmithMixed.Flag.Joint.Skew.isolated
/-- info: 'SmithMixed.Flag.Joint.Skew.isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.isolated

#check SmithMixed.Flag.Joint.Skew.maximal
/-- info: 'SmithMixed.Flag.Joint.Skew.maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.maximal

#check SmithMixed.Flag.Joint.Skew.opposite
/-- info: 'SmithMixed.Flag.Joint.Skew.opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.opposite

#check SmithMixed.Flag.Joint.Skew.pivot
/-- info: 'SmithMixed.Flag.Joint.Skew.pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.pivot

#check SmithMixed.Flag.Joint.Skew.product
/-- info: 'SmithMixed.Flag.Joint.Skew.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.product

#check SmithMixed.Flag.Joint.Skew.proportional
/-- info: 'SmithMixed.Flag.Joint.Skew.proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.proportional

#check SmithMixed.Flag.Joint.Skew.rank_two
/-- info: 'SmithMixed.Flag.Joint.Skew.rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.rank_two

#check SmithMixed.Flag.Joint.Skew.read
/-- info: 'SmithMixed.Flag.Joint.Skew.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.read

#check SmithMixed.Flag.Joint.Skew.repeated
/-- info: 'SmithMixed.Flag.Joint.Skew.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.repeated

#check SmithMixed.Flag.Joint.Skew.repeated_product
/-- info: 'SmithMixed.Flag.Joint.Skew.repeated_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.repeated_product

#check SmithMixed.Flag.Joint.Skew.split
/-- info: 'SmithMixed.Flag.Joint.Skew.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.split

#check SmithMixed.Flag.Joint.Skew.sufficient_mass
/-- info: 'SmithMixed.Flag.Joint.Skew.sufficient_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.sufficient_mass

#check SmithMixed.Flag.Joint.Skew.tied_of_zero
/-- info: 'SmithMixed.Flag.Joint.Skew.tied_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.tied_of_zero

#check SmithMixed.Flag.Joint.Skew.tied_product
/-- info: 'SmithMixed.Flag.Joint.Skew.tied_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Skew.tied_product

#check GrowthPacking.action_coeff
/-- info: 'GrowthPacking.action_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.action_coeff

#check GrowthPacking.adaptive_bound
/-- info: 'GrowthPacking.adaptive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.adaptive_bound

#check GrowthPacking.adaptive_node
/-- info: 'GrowthPacking.adaptive_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.adaptive_node

#check GrowthPacking.adaptive_rate
/-- info: 'GrowthPacking.adaptive_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.adaptive_rate

#check GrowthPacking.decoder_bound
/-- info: 'GrowthPacking.decoder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.decoder_bound

#check GrowthPacking.full_action
/-- info: 'GrowthPacking.full_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.full_action

#check GrowthPacking.full_price
/-- info: 'GrowthPacking.full_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.full_price

#check GrowthPacking.full_realizes
/-- info: 'GrowthPacking.full_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.full_realizes

#check GrowthPacking.left_bound
/-- info: 'GrowthPacking.left_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.left_bound

#check GrowthPacking.limited
/-- info: 'GrowthPacking.limited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.limited

#check GrowthPacking.portions
/-- info: 'GrowthPacking.portions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.portions

#check GrowthPacking.probe
/-- info: 'GrowthPacking.probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.probe

#check GrowthPacking.right_bound
/-- info: 'GrowthPacking.right_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.right_bound

#check GrowthPacking.shared_rate
/-- info: 'GrowthPacking.shared_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthPacking.shared_rate

#check GrowthCross.Walsh.absent
/-- info: 'GrowthCross.Walsh.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.absent

#check GrowthCross.Walsh.barrier
/-- info: 'GrowthCross.Walsh.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.barrier

#check GrowthCross.Walsh.block
/-- info: 'GrowthCross.Walsh.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.block

#check GrowthCross.Walsh.block_price
/-- info: 'GrowthCross.Walsh.block_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.block_price

#check GrowthCross.Walsh.block_strict
/-- info: 'GrowthCross.Walsh.block_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.block_strict

#check GrowthCross.Walsh.block_terms
/-- info: 'GrowthCross.Walsh.block_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.block_terms

#check GrowthCross.Walsh.cap
/-- info: 'GrowthCross.Walsh.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.cap

#check GrowthCross.Walsh.cubic
/-- info: 'GrowthCross.Walsh.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.cubic

#check GrowthCross.Walsh.cyclic
/-- info: 'GrowthCross.Walsh.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.cyclic

#check GrowthCross.Walsh.diagonal_cost
/-- info: 'GrowthCross.Walsh.diagonal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.diagonal_cost

#check GrowthCross.Walsh.distinct
/-- info: 'GrowthCross.Walsh.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.distinct

#check GrowthCross.Walsh.entry
/-- info: 'GrowthCross.Walsh.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.entry

#check GrowthCross.Walsh.failure
/-- info: 'GrowthCross.Walsh.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.failure

#check GrowthCross.Walsh.frame
/-- info: 'GrowthCross.Walsh.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.frame

#check GrowthCross.Walsh.group
/-- info: 'GrowthCross.Walsh.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.group

#check GrowthCross.Walsh.isometry
/-- info: 'GrowthCross.Walsh.isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.isometry

#check GrowthCross.Walsh.kernel
/-- info: 'GrowthCross.Walsh.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.kernel

#check GrowthCross.Walsh.lower
/-- info: 'GrowthCross.Walsh.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.lower

#check GrowthCross.Walsh.matched
/-- info: 'GrowthCross.Walsh.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.matched

#check GrowthCross.Walsh.orth
/-- info: 'GrowthCross.Walsh.orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.orth

#check GrowthCross.Walsh.pair
/-- info: 'GrowthCross.Walsh.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.pair

#check GrowthCross.Walsh.pair_exact
/-- info: 'GrowthCross.Walsh.pair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.pair_exact

#check GrowthCross.Walsh.price
/-- info: 'GrowthCross.Walsh.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.price

#check GrowthCross.Walsh.raw
/-- info: 'GrowthCross.Walsh.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.raw

#check GrowthCross.Walsh.repair_lower
/-- info: 'GrowthCross.Walsh.repair_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.repair_lower

#check GrowthCross.Walsh.repair_strict
/-- info: 'GrowthCross.Walsh.repair_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.repair_strict

#check GrowthCross.Walsh.repair_upper
/-- info: 'GrowthCross.Walsh.repair_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.repair_upper

#check GrowthCross.Walsh.residual_mass
/-- info: 'GrowthCross.Walsh.residual_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.residual_mass

#check GrowthCross.Walsh.single
/-- info: 'GrowthCross.Walsh.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.single

#check GrowthCross.Walsh.single_exact
/-- info: 'GrowthCross.Walsh.single_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.single_exact

#check GrowthCross.Walsh.size_norm
/-- info: 'GrowthCross.Walsh.size_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.size_norm

#check GrowthCross.Walsh.test
/-- info: 'GrowthCross.Walsh.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.test

#check GrowthCross.Walsh.total
/-- info: 'GrowthCross.Walsh.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.total

#check GrowthCross.Walsh.turn_gap
/-- info: 'GrowthCross.Walsh.turn_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.turn_gap

#check GrowthCross.Walsh.turn_inverse
/-- info: 'GrowthCross.Walsh.turn_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.turn_inverse

#check GrowthCross.Walsh.undo_all
/-- info: 'GrowthCross.Walsh.undo_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.undo_all

#check GrowthCross.Walsh.uniform
/-- info: 'GrowthCross.Walsh.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.uniform

#check GrowthCross.Walsh.upper
/-- info: 'GrowthCross.Walsh.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthCross.Walsh.upper

#check GrowthGrid.absorb
/-- info: 'GrowthGrid.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.absorb

#check GrowthGrid.bilinear
/-- info: 'GrowthGrid.bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.bilinear

#check GrowthGrid.boxes
/-- info: 'GrowthGrid.boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.boxes

#check GrowthGrid.cleared
/-- info: 'GrowthGrid.cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.cleared

#check GrowthGrid.cluster
/-- info: 'GrowthGrid.cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.cluster

#check GrowthGrid.collected
/-- info: 'GrowthGrid.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.collected

#check GrowthGrid.compare
/-- info: 'GrowthGrid.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.compare

#check GrowthGrid.compensate
/-- info: 'GrowthGrid.compensate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.compensate

#check GrowthGrid.dense
/-- info: 'GrowthGrid.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.dense

#check GrowthGrid.dense_cost
/-- info: 'GrowthGrid.dense_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.dense_cost

#check GrowthGrid.flip
/-- info: 'GrowthGrid.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.flip

#check GrowthGrid.hermite
/-- info: 'GrowthGrid.hermite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.hermite

#check GrowthGrid.identify
/-- info: 'GrowthGrid.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.identify

#check GrowthGrid.isolate_bound
/-- info: 'GrowthGrid.isolate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.isolate_bound

#check GrowthGrid.jet_coeff
/-- info: 'GrowthGrid.jet_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.jet_coeff

#check GrowthGrid.jet_mul
/-- info: 'GrowthGrid.jet_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.jet_mul

#check GrowthGrid.local_bound
/-- info: 'GrowthGrid.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.local_bound

#check GrowthGrid.lower
/-- info: 'GrowthGrid.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.lower

#check GrowthGrid.mahler
/-- info: 'GrowthGrid.mahler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.mahler

#check GrowthGrid.mass_prefix
/-- info: 'GrowthGrid.mass_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.mass_prefix

#check GrowthGrid.mirror
/-- info: 'GrowthGrid.mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.mirror

#check GrowthGrid.parts
/-- info: 'GrowthGrid.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.parts

#check GrowthGrid.peak
/-- info: 'GrowthGrid.peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.peak

#check GrowthGrid.rate
/-- info: 'GrowthGrid.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.rate

#check GrowthGrid.read_cost
/-- info: 'GrowthGrid.read_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.read_cost

#check GrowthGrid.real_grid
/-- info: 'GrowthGrid.real_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.real_grid

#check GrowthGrid.real_peak
/-- info: 'GrowthGrid.real_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.real_peak

#check GrowthGrid.realize_limit
/-- info: 'GrowthGrid.realize_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.realize_limit

#check GrowthGrid.reflection
/-- info: 'GrowthGrid.reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.reflection

#check GrowthGrid.right
/-- info: 'GrowthGrid.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.right

#check GrowthGrid.shared
/-- info: 'GrowthGrid.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.shared

#check GrowthGrid.single
/-- info: 'GrowthGrid.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.single

#check GrowthGrid.step
/-- info: 'GrowthGrid.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.step

#check GrowthGrid.strip
/-- info: 'GrowthGrid.strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.strip

#check GrowthGrid.together
/-- info: 'GrowthGrid.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.together

#check GrowthGrid.turn_bound
/-- info: 'GrowthGrid.turn_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.turn_bound

#check GrowthGrid.unshift
/-- info: 'GrowthGrid.unshift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.unshift

#check GrowthGrid.upper
/-- info: 'GrowthGrid.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthGrid.upper

#check SmithGauge.TreeIncidence.wide_left
/-- info: 'SmithGauge.TreeIncidence.wide_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.wide_left

#check SmithGauge.TreeIncidence.wide_regular
/-- info: 'SmithGauge.TreeIncidence.wide_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.wide_regular

#check SmithGauge.certified_add_wide
/-- info: 'SmithGauge.certified_add_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_wide

#check SmithGauge.polygon_of_single
/-- info: 'SmithGauge.polygon_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.polygon_of_single

#check SmithGauge.polygon_site
/-- info: 'SmithGauge.polygon_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.polygon_site

#check SmithGauge.wide_test
/-- info: 'SmithGauge.wide_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.wide_test

#check SmithMixed.Flag.Joint.Wide.characterization
/-- info: 'SmithMixed.Flag.Joint.Wide.characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.characterization

#check SmithMixed.Flag.Joint.Wide.corner
/-- info: 'SmithMixed.Flag.Joint.Wide.corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.corner

#check SmithMixed.Flag.Joint.Wide.leaf_full
/-- info: 'SmithMixed.Flag.Joint.Wide.leaf_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.leaf_full

#check SmithMixed.Flag.Joint.Wide.live_stable
/-- info: 'SmithMixed.Flag.Joint.Wide.live_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.live_stable

#check SmithMixed.Flag.Joint.Wide.mean
/-- info: 'SmithMixed.Flag.Joint.Wide.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.mean

#check SmithMixed.Flag.Joint.Wide.of_pairs
/-- info: 'SmithMixed.Flag.Joint.Wide.of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.of_pairs

#check SmithMixed.Flag.Joint.Wide.passive
/-- info: 'SmithMixed.Flag.Joint.Wide.passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.passive

#check SmithMixed.Flag.Joint.Wide.passive_pairs
/-- info: 'SmithMixed.Flag.Joint.Wide.passive_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.passive_pairs

#check SmithMixed.Flag.Joint.Wide.polygon
/-- info: 'SmithMixed.Flag.Joint.Wide.polygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.polygon

#check SmithMixed.Flag.Joint.Wide.product
/-- info: 'SmithMixed.Flag.Joint.Wide.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.product

#check SmithMixed.Flag.Joint.Wide.realize
/-- info: 'SmithMixed.Flag.Joint.Wide.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.realize

#check SmithMixed.Flag.Joint.Wide.row
/-- info: 'SmithMixed.Flag.Joint.Wide.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.row

#check SmithMixed.Flag.Joint.Wide.single
/-- info: 'SmithMixed.Flag.Joint.Wide.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.single

#check SmithMixed.Flag.Joint.Wide.single_det
/-- info: 'SmithMixed.Flag.Joint.Wide.single_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.single_det

#check SmithMixed.Flag.Joint.Wide.single_pairs
/-- info: 'SmithMixed.Flag.Joint.Wide.single_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.single_pairs

#check SmithMixed.Flag.Joint.Wide.stable
/-- info: 'SmithMixed.Flag.Joint.Wide.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.stable

#check SmithMixed.Flag.Joint.Wide.thin_of_one
/-- info: 'SmithMixed.Flag.Joint.Wide.thin_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Wide.thin_of_one

#check GrowthBasis.Dual.amgm
/-- info: 'GrowthBasis.Dual.amgm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.amgm

#check GrowthBasis.Dual.cubic
/-- info: 'GrowthBasis.Dual.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.cubic

#check GrowthBasis.Dual.energy
/-- info: 'GrowthBasis.Dual.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.energy

#check GrowthBasis.Dual.gram
/-- info: 'GrowthBasis.Dual.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.gram

#check GrowthBasis.Dual.holder
/-- info: 'GrowthBasis.Dual.holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.holder

#check GrowthBasis.Dual.light
/-- info: 'GrowthBasis.Dual.light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.light

#check GrowthBasis.Dual.pairing
/-- info: 'GrowthBasis.Dual.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.pairing

#check GrowthBasis.Dual.perturb
/-- info: 'GrowthBasis.Dual.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.perturb

#check GrowthBasis.Dual.restrict
/-- info: 'GrowthBasis.Dual.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.restrict

#check GrowthBasis.Dual.size
/-- info: 'GrowthBasis.Dual.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.size

#check GrowthBasis.Dual.small
/-- info: 'GrowthBasis.Dual.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.small

#check GrowthBasis.Dual.small_sum
/-- info: 'GrowthBasis.Dual.small_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.small_sum

#check GrowthBasis.Dual.solve
/-- info: 'GrowthBasis.Dual.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.solve

#check GrowthBasis.Dual.trace_bound
/-- info: 'GrowthBasis.Dual.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.trace_bound

#check GrowthBasis.Dual.triple
/-- info: 'GrowthBasis.Dual.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.triple

#check GrowthBasis.Dual.weight_norm
/-- info: 'GrowthBasis.Dual.weight_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.weight_norm

#check GrowthBasis.Dual.weight_pair
/-- info: 'GrowthBasis.Dual.weight_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.Dual.weight_pair

#check GrowthBasis.aggregate
/-- info: 'GrowthBasis.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.aggregate

#check GrowthBasis.all_bases
/-- info: 'GrowthBasis.all_bases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.all_bases

#check GrowthBasis.approx_degree
/-- info: 'GrowthBasis.approx_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.approx_degree

#check GrowthBasis.atom
/-- info: 'GrowthBasis.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.atom

#check GrowthBasis.capacity_degree
/-- info: 'GrowthBasis.capacity_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.capacity_degree

#check GrowthBasis.caps
/-- info: 'GrowthBasis.caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.caps

#check GrowthBasis.common
/-- info: 'GrowthBasis.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.common

#check GrowthBasis.cover
/-- info: 'GrowthBasis.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.cover

#check GrowthBasis.cube
/-- info: 'GrowthBasis.cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.cube

#check GrowthBasis.exact_degree
/-- info: 'GrowthBasis.exact_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.exact_degree

#check GrowthBasis.exact_mask
/-- info: 'GrowthBasis.exact_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.exact_mask

#check GrowthBasis.exact_penalty
/-- info: 'GrowthBasis.exact_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.exact_penalty

#check GrowthBasis.exact_tests
/-- info: 'GrowthBasis.exact_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.exact_tests

#check GrowthBasis.finite_tests
/-- info: 'GrowthBasis.finite_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.finite_tests

#check GrowthBasis.grouped
/-- info: 'GrowthBasis.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.grouped

#check GrowthBasis.label_cap
/-- info: 'GrowthBasis.label_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.label_cap

#check GrowthBasis.left_basis
/-- info: 'GrowthBasis.left_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.left_basis

#check GrowthBasis.local_cube
/-- info: 'GrowthBasis.local_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.local_cube

#check GrowthBasis.many
/-- info: 'GrowthBasis.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.many

#check GrowthBasis.many_degree
/-- info: 'GrowthBasis.many_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.many_degree

#check GrowthBasis.mask_bound
/-- info: 'GrowthBasis.mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.mask_bound

#check GrowthBasis.mask_sum
/-- info: 'GrowthBasis.mask_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.mask_sum

#check GrowthBasis.masks
/-- info: 'GrowthBasis.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.masks

#check GrowthBasis.normalized
/-- info: 'GrowthBasis.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.normalized

#check GrowthBasis.off_mask
/-- info: 'GrowthBasis.off_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.off_mask

#check GrowthBasis.on_mask
/-- info: 'GrowthBasis.on_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.on_mask

#check GrowthBasis.rigidity
/-- info: 'GrowthBasis.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.rigidity

#check GrowthBasis.single_mask
/-- info: 'GrowthBasis.single_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.single_mask

#check GrowthBasis.submass
/-- info: 'GrowthBasis.submass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.submass

#check GrowthBasis.svd
/-- info: 'GrowthBasis.svd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.svd

#check GrowthBasis.tail_approx
/-- info: 'GrowthBasis.tail_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.tail_approx

#check GrowthBasis.weighted
/-- info: 'GrowthBasis.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.weighted

#check GrowthBasis.weighted_degree
/-- info: 'GrowthBasis.weighted_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthBasis.weighted_degree

#check GrowthMub.basis
/-- info: 'GrowthMub.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.basis

#check GrowthMub.block_energy
/-- info: 'GrowthMub.block_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.block_energy

#check GrowthMub.coherence
/-- info: 'GrowthMub.coherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.coherence

#check GrowthMub.collision
/-- info: 'GrowthMub.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.collision

#check GrowthMub.design
/-- info: 'GrowthMub.design' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.design

#check GrowthMub.distinct
/-- info: 'GrowthMub.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.distinct

#check GrowthMub.encode_norm
/-- info: 'GrowthMub.encode_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.encode_norm

#check GrowthMub.energy
/-- info: 'GrowthMub.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.energy

#check GrowthMub.exists_frame
/-- info: 'GrowthMub.exists_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.exists_frame

#check GrowthMub.expand
/-- info: 'GrowthMub.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.expand

#check GrowthMub.finite_lower
/-- info: 'GrowthMub.finite_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.finite_lower

#check GrowthMub.flip_indices
/-- info: 'GrowthMub.flip_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.flip_indices

#check GrowthMub.frame
/-- info: 'GrowthMub.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.frame

#check GrowthMub.gauss
/-- info: 'GrowthMub.gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.gauss

#check GrowthMub.injective_off
/-- info: 'GrowthMub.injective_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.injective_off

#check GrowthMub.lower
/-- info: 'GrowthMub.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.lower

#check GrowthMub.off_bessel
/-- info: 'GrowthMub.off_bessel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_bessel

#check GrowthMub.off_coherence
/-- info: 'GrowthMub.off_coherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_coherence

#check GrowthMub.off_identity
/-- info: 'GrowthMub.off_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_identity

#check GrowthMub.off_leg
/-- info: 'GrowthMub.off_leg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_leg

#check GrowthMub.off_sharp
/-- info: 'GrowthMub.off_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_sharp

#check GrowthMub.off_trace
/-- info: 'GrowthMub.off_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.off_trace

#check GrowthMub.ortho
/-- info: 'GrowthMub.ortho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.ortho

#check GrowthMub.quadratic
/-- info: 'GrowthMub.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.quadratic

#check GrowthMub.sign_flip
/-- info: 'GrowthMub.sign_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.sign_flip

#check GrowthMub.sign_psd
/-- info: 'GrowthMub.sign_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.sign_psd

#check GrowthMub.total
/-- info: 'GrowthMub.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.total

#check GrowthMub.unit
/-- info: 'GrowthMub.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthMub.unit

#check GrowthOrbit.PSD
/-- info: 'GrowthOrbit.PSD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.PSD

#check GrowthOrbit.block_one
/-- info: 'GrowthOrbit.block_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.block_one

#check GrowthOrbit.bound
/-- info: 'GrowthOrbit.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.bound

#check GrowthOrbit.cancel
/-- info: 'GrowthOrbit.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.cancel

#check GrowthOrbit.correction
/-- info: 'GrowthOrbit.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.correction

#check GrowthOrbit.cost
/-- info: 'GrowthOrbit.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.cost

#check GrowthOrbit.critical
/-- info: 'GrowthOrbit.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.critical

#check GrowthOrbit.cross
/-- info: 'GrowthOrbit.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.cross

#check GrowthOrbit.dual
/-- info: 'GrowthOrbit.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.dual

#check GrowthOrbit.elementary
/-- info: 'GrowthOrbit.elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.elementary

#check GrowthOrbit.energy
/-- info: 'GrowthOrbit.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.energy

#check GrowthOrbit.frame_bound
/-- info: 'GrowthOrbit.frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.frame_bound

#check GrowthOrbit.from_sample
/-- info: 'GrowthOrbit.from_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.from_sample

#check GrowthOrbit.frontier
/-- info: 'GrowthOrbit.frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.frontier

#check GrowthOrbit.global_error
/-- info: 'GrowthOrbit.global_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.global_error

#check GrowthOrbit.hit
/-- info: 'GrowthOrbit.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.hit

#check GrowthOrbit.mass
/-- info: 'GrowthOrbit.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.mass

#check GrowthOrbit.mix_trace
/-- info: 'GrowthOrbit.mix_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.mix_trace

#check GrowthOrbit.model
/-- info: 'GrowthOrbit.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.model

#check GrowthOrbit.offsets
/-- info: 'GrowthOrbit.offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.offsets

#check GrowthOrbit.outside
/-- info: 'GrowthOrbit.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.outside

#check GrowthOrbit.overlap
/-- info: 'GrowthOrbit.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.overlap

#check GrowthOrbit.penalty
/-- info: 'GrowthOrbit.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.penalty

#check GrowthOrbit.rank
/-- info: 'GrowthOrbit.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.rank

#check GrowthOrbit.rate
/-- info: 'GrowthOrbit.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.rate

#check GrowthOrbit.residual
/-- info: 'GrowthOrbit.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.residual

#check GrowthOrbit.response
/-- info: 'GrowthOrbit.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.response

#check GrowthOrbit.row
/-- info: 'GrowthOrbit.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.row

#check GrowthOrbit.sandwich
/-- info: 'GrowthOrbit.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.sandwich

#check GrowthOrbit.second
/-- info: 'GrowthOrbit.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.second

#check GrowthOrbit.sees
/-- info: 'GrowthOrbit.sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.sees

#check GrowthOrbit.select
/-- info: 'GrowthOrbit.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.select

#check GrowthOrbit.signed
/-- info: 'GrowthOrbit.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.signed

#check GrowthOrbit.signs
/-- info: 'GrowthOrbit.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.signs

#check GrowthOrbit.size
/-- info: 'GrowthOrbit.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.size

#check GrowthOrbit.slice
/-- info: 'GrowthOrbit.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.slice

#check GrowthOrbit.triple
/-- info: 'GrowthOrbit.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.triple

#check GrowthOrbit.unique
/-- info: 'GrowthOrbit.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.unique

#check GrowthOrbit.unit_test
/-- info: 'GrowthOrbit.unit_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.unit_test

#check GrowthOrbit.unmask
/-- info: 'GrowthOrbit.unmask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.unmask

#check GrowthOrbit.upper
/-- info: 'GrowthOrbit.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.upper

#check SmithGauge.TreeIncidence.inside_graph
/-- info: 'SmithGauge.TreeIncidence.inside_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.inside_graph

#check SmithGauge.TreeIncidence.inside_left
/-- info: 'SmithGauge.TreeIncidence.inside_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.inside_left

#check SmithGauge.TreeIncidence.inside_pair
/-- info: 'SmithGauge.TreeIncidence.inside_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.inside_pair

#check SmithGauge.TreeIncidence.inside_regular
/-- info: 'SmithGauge.TreeIncidence.inside_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.TreeIncidence.inside_regular

#check SmithGauge.certified_add_graph
/-- info: 'SmithGauge.certified_add_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_graph

#check SmithGauge.certified_add_inside
/-- info: 'SmithGauge.certified_add_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.certified_add_inside

#check SmithGauge.graph_site
/-- info: 'SmithGauge.graph_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.graph_site

#check SmithGauge.graph_test
/-- info: 'SmithGauge.graph_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.graph_test

#check SmithGauge.inside_site
/-- info: 'SmithGauge.inside_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.inside_site

#check SmithGauge.inside_test
/-- info: 'SmithGauge.inside_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithGauge.inside_test

#check SmithMixed.Flag.Joint.Inside.adapted
/-- info: 'SmithMixed.Flag.Joint.Inside.adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.adapted

#check SmithMixed.Flag.Joint.Inside.allocate
/-- info: 'SmithMixed.Flag.Joint.Inside.allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.allocate

#check SmithMixed.Flag.Joint.Inside.automatic
/-- info: 'SmithMixed.Flag.Joint.Inside.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.automatic

#check SmithMixed.Flag.Joint.Inside.automatic_product
/-- info: 'SmithMixed.Flag.Joint.Inside.automatic_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.automatic_product

#check SmithMixed.Flag.Joint.Inside.complete
/-- info: 'SmithMixed.Flag.Joint.Inside.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.complete

#check SmithMixed.Flag.Joint.Inside.defect
/-- info: 'SmithMixed.Flag.Joint.Inside.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.defect

#check SmithMixed.Flag.Joint.Inside.dense_sections
/-- info: 'SmithMixed.Flag.Joint.Inside.dense_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.dense_sections

#check SmithMixed.Flag.Joint.Inside.determinant
/-- info: 'SmithMixed.Flag.Joint.Inside.determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.determinant

#check SmithMixed.Flag.Joint.Inside.edge
/-- info: 'SmithMixed.Flag.Joint.Inside.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.edge

#check SmithMixed.Flag.Joint.Inside.enough
/-- info: 'SmithMixed.Flag.Joint.Inside.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.enough

#check SmithMixed.Flag.Joint.Inside.family
/-- info: 'SmithMixed.Flag.Joint.Inside.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.family

#check SmithMixed.Flag.Joint.Inside.flow
/-- info: 'SmithMixed.Flag.Joint.Inside.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.flow

#check SmithMixed.Flag.Joint.Inside.flow_mean
/-- info: 'SmithMixed.Flag.Joint.Inside.flow_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.flow_mean

#check SmithMixed.Flag.Joint.Inside.graph
/-- info: 'SmithMixed.Flag.Joint.Inside.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.graph

#check SmithMixed.Flag.Joint.Inside.leaf
/-- info: 'SmithMixed.Flag.Joint.Inside.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.leaf

#check SmithMixed.Flag.Joint.Inside.minimum_pair
/-- info: 'SmithMixed.Flag.Joint.Inside.minimum_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.minimum_pair

#check SmithMixed.Flag.Joint.Inside.minor
/-- info: 'SmithMixed.Flag.Joint.Inside.minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.minor

#check SmithMixed.Flag.Joint.Inside.pair_mean
/-- info: 'SmithMixed.Flag.Joint.Inside.pair_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.pair_mean

#check SmithMixed.Flag.Joint.Inside.price_bound
/-- info: 'SmithMixed.Flag.Joint.Inside.price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.price_bound

#check SmithMixed.Flag.Joint.Inside.proportional
/-- info: 'SmithMixed.Flag.Joint.Inside.proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.proportional

#check SmithMixed.Flag.Joint.Inside.rank_low
/-- info: 'SmithMixed.Flag.Joint.Inside.rank_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.rank_low

#check SmithMixed.Flag.Joint.Inside.rank_product
/-- info: 'SmithMixed.Flag.Joint.Inside.rank_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.rank_product

#check SmithMixed.Flag.Joint.Inside.realized
/-- info: 'SmithMixed.Flag.Joint.Inside.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.realized

#check SmithMixed.Flag.Joint.Inside.reweight
/-- info: 'SmithMixed.Flag.Joint.Inside.reweight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.reweight

#check SmithMixed.Flag.Joint.Inside.singleton
/-- info: 'SmithMixed.Flag.Joint.Inside.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.singleton

#check SmithMixed.Flag.Joint.Inside.tilt
/-- info: 'SmithMixed.Flag.Joint.Inside.tilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.tilt

#check SmithMixed.Flag.Joint.Inside.weighted_of_zero
/-- info: 'SmithMixed.Flag.Joint.Inside.weighted_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.weighted_of_zero

#check SmithMixed.Flag.Joint.Inside.weighted_product
/-- info: 'SmithMixed.Flag.Joint.Inside.weighted_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmithMixed.Flag.Joint.Inside.weighted_product

#check GrowthOrbit.absolute
/-- info: 'GrowthOrbit.absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.absolute

#check GrowthOrbit.aggregate
/-- info: 'GrowthOrbit.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.aggregate

#check GrowthOrbit.partial_bound
/-- info: 'GrowthOrbit.partial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.partial_bound

#check GrowthOrbit.pressure
/-- info: 'GrowthOrbit.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.pressure

#check GrowthOrbit.raw_trace
/-- info: 'GrowthOrbit.raw_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.raw_trace

#check GrowthOrbit.retained
/-- info: 'GrowthOrbit.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.retained

#check GrowthOrbit.retention
/-- info: 'GrowthOrbit.retention' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrowthOrbit.retention
