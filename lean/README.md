# Lean proofs

* [001. Product count and coefficient growth](docs/001.md)
* [002. Finite-place product law](docs/002.md)
* [003. Uniform increase](docs/003.md)
* [004. Tree prices and coherent routing](docs/004.md)
* [005. Noisy recall at a random read time](docs/005.md)
* [006. Smith costs on trees and adelic comparison](docs/006.md)
* [007. A four-party restriction rate determined by the Euclidean square](docs/007.md)
* [008. Square prices and hypergraph elimination](docs/008.md)
* [009. Fixed-budget growth, exact and robust certificates](docs/009.md)
* [010. A quantitative tradeoff for matrix multiplication](docs/010.md)
* [011. A rank-dependent growth bound for matrix multiplication](docs/011.md)
* [012. Why separate changes of basis miss the cost of fast multiplication](docs/012.md)
* [013. Signed tests for growth in exact multiplication](docs/013.md)
* [014. The growth cost of separating a shared leg](docs/014.md)
* [015. A weighted spectral obstruction and a bound for efficient formulas](docs/015.md)
* [016. Residue certificates at arbitrary bases](docs/016.md)
* [017. A one-wire transpose, the rank signature and growth](docs/017.md)
* [018. Joint optimization limits concentration on all three legs](docs/018.md)
* [019. Recomposition across a shared-leg restriction](docs/019.md)
* [020. Ultralimit attainment for fixed network orbits](docs/020.md)
* [021. Power traces, signed cancellation and coefficient growth](docs/021.md)
* [022. Large mixed-trace cancellation with positive individual traces](docs/022.md)
* [023. Reconstruction and intrinsic Smith costs from full cuts](docs/023.md)
* [024. Arbitrary mixed residue products from one-factor detection](docs/024.md)
* [025. Compression and the intrinsic finite-place price](docs/025.md)
* [026. From signed columns to weighted detection](docs/026.md)
* [027. Many independent labels after projecting one coefficient space](docs/027.md)
* [028. How many Fourier copies must interact?](docs/028.md)
* [029. A cost bound for splitting compensated cycles](docs/029.md)
* [030. Mixing interpolation points in the original Fourier separation](docs/030.md)
* [031. A uniform finite-place bound from supports](docs/031.md)
* [032. A product-formula comparison for diagonal changes of basis](docs/032.md)
* [033. Finite linear certificates for one family](docs/033.md)
* [034. Many disjoint negative pairs under three coefficient projections](docs/034.md)
* [035. Fourier batches with internal matrix multiplication](docs/035.md)
* [036. How nearly sparse can the coefficients be?](docs/036.md)
* [037. An additive growth bound for every product count](docs/037.md)
* [038. Matching at prescribed spectral cutoffs](docs/038.md)
* [039. A simultaneous asymptotic sum inequality for exact formulas](docs/039.md)
* [040. From one degree to one-family detection](docs/040.md)
* [041. Equality of the Smith and support prices outside finitely many primes](docs/041.md)
* [042. Approximate coefficient ranks and simultaneous independence](docs/042.md)
* [043. Signed matching and off-diagonal energy on two legs](docs/043.md)
* [044. Two rank bounds for recomposition](docs/044.md)
* [045. The zero-parameter limit at every densely valued embedding](docs/045.md)
* [046. Smith price additivity on paths and on trees with one restricted input](docs/046.md)
* [047. Opposite diagonal tensors inside every sufficiently short exact formula](docs/047.md)
* [048. Which singular directions must carry multiplication?](docs/048.md)
* [049. A uniform cyclic equality test for the rank–growth problem](docs/049.md)
* [050. Two shared bonds suffice, and three can fail over a ground field](docs/050.md)
* [051. Independent products behind the opposite diagonal](docs/051.md)
* [052. Product columns force many correlated pairs](docs/052.md)
* [053. Two Fourier restrictions on exact cyclic equality](docs/053.md)
* [054. Exact prices on the inseparable star](docs/054.md)
* [055. Simultaneous Smith costs at finitely many places](docs/055.md)
* [056. Two signed span constraints and a route to three](docs/056.md)
* [057. Two monomial encoders and an arbitrary linear decoder](docs/057.md)
* [058. A degree bound for convolution with two monomial inputs](docs/058.md)
* [059. Restricting scalars for a weighted tree](docs/059.md)
* [060. The regularized Smith price over algebraic extensions](docs/060.md)
* [061. A common measure for the three coefficient lists](docs/061.md)
* [062. One probability law for all volume-preserving changes of coefficients](docs/062.md)
* [063. What an exact phase protocol must cancel](docs/063.md)
* [064. Three binary legs with arbitrary passive families](docs/064.md)
* [065. A single probability law for growth, filters and cancellations](docs/065.md)
* [066. Three determinant tests for an exact multiplication formula](docs/066.md)
* [067. A price table test after substituting an outer multiplication](docs/067.md)
* [068. How much joint recombination can the price bound tolerate?](docs/068.md)
* [069. Biased binary flags in a grouped tensor product](docs/069.md)
* [070. Conditional entropy and growth in matrix multiplication](docs/070.md)
* [071. Cancellation in an interpolation step of matrix multiplication](docs/071.md)
* [072. Two product summands on binary branches of any degree](docs/072.md)
* [073. Shared products and target-dependent interpolation groups](docs/073.md)
* [074. A fixed-basis counterexample and the exact cost of correcting it](docs/074.md)
* [075. Higher interpolation coefficients on arbitrary real and complex grids](docs/075.md)
* [076. Binary Smith branches on the polygon equality](docs/076.md)
* [077. Changing the outer bases of a multiplication formula](docs/077.md)
* [078. Accurate on every matched wire, expensive to correct](docs/078.md)
* [079. Binary Smith products inside the polygon](docs/079.md)

[Certificates.lean](Certificates.lean) prints the public statements for the fixed-budget growth results, selected intermediate lemmas and the intrinsic Smith results. Its guarded axiom reports run in the default build. The following commands also display the statements and replay the new modules against their imports with the bundled Lean checker.

```sh
lake build
lake env lean Certificates.lean
lake env leanchecker -v GrowthBasisApprox GrowthBasisCommon GrowthBasisCover GrowthBasisDegree
lake env leanchecker -v GrowthBasisDiagonal GrowthBasisDual GrowthBasisDualCubic GrowthBasisDualGram
lake env leanchecker -v GrowthBasisDualLight GrowthBasisDualRestricted GrowthBasisDualSmall GrowthBasisDualTriple
lake env leanchecker -v GrowthBasisHolder GrowthBasisMany GrowthBasisMask GrowthBasisRotate
lake env leanchecker -v GrowthBasisSVD GrowthBasisTail GrowthBasisWeighted GrowthMubBessel
lake env leanchecker -v GrowthMubBlock GrowthMubCoherence GrowthMubDefs GrowthMubDesign
lake env leanchecker -v GrowthMubFrame GrowthMubGauss GrowthMubKernel GrowthMubLine
lake env leanchecker -v GrowthMubLower GrowthMubOff GrowthMubPhase GrowthMubQuadratic
lake env leanchecker -v GrowthMubSharp GrowthMubSign GrowthMubSignFlip GrowthMubSignPSD
lake env leanchecker -v GrowthOrbitBlock GrowthOrbitBudget GrowthOrbitCancel GrowthOrbitChange
lake env leanchecker -v GrowthOrbitCritical GrowthOrbitDictionary GrowthOrbitEnergy GrowthOrbitEstimate
lake env leanchecker -v GrowthOrbitFrontier GrowthOrbitModel GrowthOrbitPartial GrowthOrbitPenalty
lake env leanchecker -v GrowthOrbitProbe GrowthOrbitProject GrowthOrbitRate GrowthOrbitRepair
lake env leanchecker -v GrowthOrbitRetention GrowthOrbitScale GrowthOrbitSelect GrowthOrbitShift
lake env leanchecker -v GrowthOrbitSigned GrowthOrbitTable GrowthOrbitWeights SmithInsideAllocate
lake env leanchecker -v SmithInsideAutomatic SmithInsideComplete SmithInsideDefect SmithInsideEdge
lake env leanchecker -v SmithInsideFamily SmithInsideFlip SmithInsideFlow SmithInsideGraph
lake env leanchecker -v SmithInsideGraphNetwork SmithInsideGraphTree SmithInsideMean SmithInsideMinor
lake env leanchecker -v SmithInsideNetwork SmithInsidePair SmithInsidePrice SmithInsideProduct
lake env leanchecker -v SmithInsideRank SmithInsideReweight SmithInsideTree SmithInsideWeights
lake env leanchecker -v GrowthCrossWalshBlocks GrowthCrossWalshBudget GrowthCrossWalshFrame GrowthCrossWalshGauge GrowthCrossWalshGroup GrowthCrossWalshMatched GrowthCrossWalshParity GrowthCrossWalshPinch
lake env leanchecker -v GrowthCrossWalshRepair GrowthCrossWalshResidual GrowthCrossWalshSize GrowthCrossWalshTable GrowthCrossWalshUndo GrowthCrossWalshWeight GrowthCrossWalshWitness GrowthGridBoxes
lake env leanchecker -v GrowthGridCompare GrowthGridDense GrowthGridExact GrowthGridGroup GrowthGridHermite GrowthGridLocal GrowthGridMahler GrowthGridMass
lake env leanchecker -v GrowthGridPeak GrowthGridPrice GrowthGridProbe GrowthGridRate GrowthGridReal GrowthGridReflect GrowthGridReverse GrowthGridSegment
lake env leanchecker -v GrowthGridShared GrowthGridSquare SmithWideCharacter SmithWideMatrix SmithWideMean SmithWideNetwork SmithWidePassive SmithWidePolygon
lake env leanchecker -v SmithWideProduct SmithWideRows SmithWideSingle SmithWideSupport SmithWideTree
lake env leanchecker -v GrowthPackingAdaptive GrowthPackingAdaptiveRate GrowthPackingProbe GrowthPackingShared GrowthPackingSharedDense GrowthPackingSharedRate
lake env leanchecker -v GrowthConditional GrowthConditionalGain GrowthConditionalLatin GrowthConditionalLaw GrowthConditionalLift GrowthConditionalPrice GrowthConditionalTest GrowthPacking
lake env leanchecker -v GrowthPackingBranch GrowthPackingCost GrowthPackingDense GrowthPackingGrid GrowthPackingGrowth GrowthPackingPooledCost GrowthPackingPools GrowthPackingRate
lake env leanchecker -v GrowthPackingRecover GrowthPackingSpacing GrowthPackingSparse GrowthRecord GrowthRecordCost GrowthRecordInfo GrowthRecordPair GrowthSliceDefs
lake env leanchecker -v GrowthSliceFrame GrowthSliceLaw GrowthSliceLift GrowthSliceRank SmithSkewCover SmithSkewFace SmithSkewFamily SmithSkewFlex
lake env leanchecker -v SmithSkewForced SmithSkewLine SmithSkewMaximum SmithSkewNetwork SmithSkewPivot SmithSkewProduct SmithSkewRank SmithSkewRepeated
lake env leanchecker -v SmithSkewSplit SmithSkewTied SmithSkewTree
lake env leanchecker -v GrowthLatin GrowthLatinGroup GrowthLatinSize
lake env leanchecker -v GrowthChannel GrowthChannelCost GrowthChannelCover GrowthChannelShared GrowthFusionAttenuate GrowthFusionBand GrowthFusionDiscount GrowthFusionException
lake env leanchecker -v GrowthFusionGeometry GrowthFusionGroups GrowthFusionLatin GrowthFusionLaw GrowthFusionPacked GrowthFusionReplace GrowthFusionResidual GrowthFusionStretch
lake env leanchecker -v GrowthFusionTent GrowthSignal GrowthSignalCore GrowthSignalDelete GrowthSignalOpenAI GrowthSignalOuter GrowthSignalRank GrowthSignalRobust
lake env leanchecker -v GrowthSignalShared GrowthSignalTail GrowthSignalWeight GrowthVolumeCost GrowthVolumeEntropy GrowthVolumeJoint GrowthVolumeLaw GrowthVolumeLower
lake env leanchecker -v GrowthVolumeReal GrowthVolumeScore GrowthVolumeSupport GrowthVolumeTrace GrowthVolumeWhite SmithBiasChart SmithBiasNetwork SmithBiasTree
lake env leanchecker -v SmithBiasedAxis SmithBiasedBinary SmithBiasedComplete SmithBiasedDiag SmithBiasedFlat SmithBiasedGrid SmithBiasedHigh SmithBiasedMove
lake env leanchecker -v SmithBiasedPencil SmithBiasedProbe SmithBiasedProduct SmithBiasedProject SmithBiasedRay SmithBiasedReuse SmithBiasedRich SmithBiasedSite
lake env leanchecker -v SmithBiasedSlice
lake env leanchecker -v GrowthFilter GrowthFilterCover GrowthFilterFamily GrowthFilterFrame GrowthFilterLaw GrowthFilterLower GrowthFilterMid GrowthFilterNear
lake env leanchecker -v GrowthFilterPad GrowthFilterRanks GrowthFilterShrink GrowthFilterSlope GrowthFilterSpan GrowthFilterSpectral GrowthFilterTail GrowthPulse
lake env leanchecker -v GrowthPulseAggregate GrowthPulseAnchor GrowthPulseCore GrowthPulseDecoder GrowthPulseLeak GrowthPulseMean GrowthPulseTrace GrowthPulseWeight
lake env leanchecker -v GrowthSaturation GrowthSaturationBound GrowthSaturationEnds GrowthSaturationExact GrowthTransfer GrowthTransferCover GrowthTransferError GrowthTransferFilter
lake env leanchecker -v GrowthTransferLarge GrowthTransferTriple GrowthTransferTuned GrowthTriple GrowthTripleAdapt GrowthTripleBalance GrowthTripleBase GrowthTripleDual
lake env leanchecker -v GrowthTripleErrorAdapt GrowthTripleErrorModel GrowthTripleErrorRank GrowthTripleErrorTensor GrowthTripleExact GrowthTripleFlag GrowthTripleLarge GrowthTripleModel
lake env leanchecker -v GrowthTripleObstruction GrowthTripleProject GrowthTripleQuadratic GrowthTripleRobust GrowthTripleSharp GrowthTripleTarget GrowthTripleTune GrowthTripleYoung
lake env leanchecker -v SmithBranchBinary SmithBranchChange SmithBranchCorner SmithBranchFlat SmithBranchGeneric SmithBranchMinor SmithBranchNetwork SmithBranchPencil
lake env leanchecker -v SmithBranchProduct SmithBranchRegular SmithBranchRich SmithBranchSeparate SmithBranchSite SmithBranchSlice SmithBranchTree SmithBranchW
lake env leanchecker -v GrowthAnchor GrowthAnchorBlock GrowthAnchorGroup GrowthAnchorMoment GrowthAnchorRank GrowthAnchorSupport GrowthJoint GrowthJointCert
lake env leanchecker -v GrowthJointCut GrowthJointExchange GrowthJointFejer GrowthJointLaw GrowthJointRect GrowthJointResolve GrowthJointTensor GrowthJointTent
lake env leanchecker -v GrowthJointThree GrowthMask GrowthMaskCollision GrowthMaskCount GrowthMaskMetric GrowthMaskNear GrowthMaskOrder GrowthMaskSparse
lake env leanchecker -v GrowthSigned GrowthSignedCover GrowthSignedFull SmithDescentBasis SmithDescentBound SmithDescentComplete SmithDescentCost SmithDescentIntegral
lake env leanchecker -v SmithDescentInterpolation SmithDescentLabel SmithDescentLaws SmithDescentNodes SmithDescentPower SmithDescentRecipe SmithDescentRegular SmithDescentResidue
lake env leanchecker -v SmithDescentWitness SmithSquare SmithSquareAlgebraic SmithSquareBridge SmithSquareClosure SmithSquareCompare SmithSquareCuts SmithSquareExact
lake env leanchecker -v SmithSquarePrice SmithSquareProduct SmithSquareSpan SmithSquareTransfer SmithSquareTrivial SmithSquareUniform
lake env leanchecker -v GrowthFraction GrowthFractionRank GrowthFractionFrame GrowthFractionEntropy GrowthFractionLaw GrowthFractionRect
lake env leanchecker -v GrowthLens GrowthLensBand GrowthLensClip GrowthLensDelete GrowthLensGraph GrowthLensIndependent GrowthLensMatching GrowthLensModes
lake env leanchecker -v GrowthLensSparse GrowthLensTurn GrowthLensWindow GrowthPartner GrowthPartnerCost GrowthPartnerExact GrowthPartnerFamily GrowthPartnerMinor
lake env leanchecker -v GrowthPartnerRepair GrowthPartnerSlice GrowthPartnerStrong GrowthPartnerTail GrowthPartnerWitness GrowthSeed GrowthSeedAffine GrowthSeedChirp
lake env leanchecker -v GrowthSeedCover GrowthSeedMass GrowthSeedRobust GrowthSeedRows GrowthSeedSpread GrowthSeedTransform GrowthSeedUniform GrowthSeedWidths
lake env leanchecker -v SmithRootAncilla SmithRootBalance SmithRootCertificate SmithRootEntropy SmithRootExact SmithRootGap SmithRootLeaves SmithRootMove
lake env leanchecker -v SmithRootOblique SmithRootPair SmithRootPermute SmithRootPhysical SmithRootPower SmithRootRatio SmithRootRegular SmithRootShear
lake env leanchecker -v SmithRootW SmithWeak SmithWeakAbsolute SmithWeakCommon SmithWeakLift SmithWeakOrbit SmithWeakSum SmithWeakTree
lake env leanchecker -v SmithRootHahn
lake env leanchecker -v GrowthChord GrowthChordFamily GrowthChordFrame GrowthChordGap GrowthChordInverse GrowthChordMoment GrowthChordPolar GrowthChordSignal
lake env leanchecker -v GrowthChordWindow GrowthCircuit GrowthCircuitDense GrowthCircuitEqual GrowthCircuitLift GrowthCircuitMoment GrowthCircuitPhase GrowthCircuitPick
lake env leanchecker -v GrowthCircuitReal GrowthCircuitRotate GrowthCircuitSigns GrowthCircuitTypes GrowthCircuitUniform GrowthCircuitWalsh GrowthVolume GrowthVolumeDiag
lake env leanchecker -v GrowthVolumeExact GrowthVolumeExtract GrowthVolumeFamily GrowthVolumeMap GrowthVolumeMax GrowthVolumeOpposite GrowthVolumeProbe GrowthVolumeRelative
lake env leanchecker -v GrowthVolumeStep SmithHahn SmithHahnResidue SmithHahnStar SmithOverlapApart SmithOverlapCertificate SmithOverlapChart SmithOverlapDrop
lake env leanchecker -v SmithOverlapEval SmithOverlapGrid SmithOverlapLayer SmithOverlapNetwork SmithOverlapOffset SmithOverlapPivot SmithOverlapProduct SmithOverlapResidue
lake env leanchecker -v SmithOverlapSaturation SmithOverlapSharp SmithOverlapShear SmithOverlapSlope SmithOverlapStage SmithOverlapStar SmithOverlapTransfer SmithOverlapTree
lake env leanchecker -v GrowthCrossArm GrowthCrossBudget GrowthCrossCost GrowthCrossEnergy GrowthCrossFind GrowthCrossFork GrowthCrossHarmonic GrowthCrossLeak
lake env leanchecker -v GrowthCrossMass GrowthCrossPartner GrowthCrossSelect GrowthCrossSigned GrowthCrossWitness GrowthFusion GrowthFusionBalance GrowthFusionClip
lake env leanchecker -v GrowthFusionFrame GrowthFusionInternal GrowthFusionLabels GrowthFusionLower GrowthFusionMaps GrowthFusionOpenAI GrowthFusionProjection GrowthFusionRecompile
lake env leanchecker -v GrowthFusionShared GrowthFusionUpper GrowthSpill GrowthSpillAlgorithm GrowthSpillChoose GrowthSpillClip GrowthSpillDelete GrowthSpillFamily
lake env leanchecker -v GrowthSpillIndependent GrowthSpillMain GrowthSpillMany GrowthSpillRank GrowthSpillRaw GrowthSpillSpectrum GrowthSpillTest GrowthSpillTotal
lake env leanchecker -v SmithBridgeChart SmithBridgeCosts SmithBridgeCross SmithBridgeForest SmithBridgeForestSlope SmithBridgeGreedy SmithBridgeMass SmithBridgeNetwork
lake env leanchecker -v SmithBridgeOffset SmithBridgeOneSide SmithBridgePath SmithBridgePivot SmithBridgeResponse SmithBridgeSide SmithBridgeSlice SmithBridgeSlope
lake env leanchecker -v SmithBridgeSpace SmithBridgeTail SmithBridgeThin SmithBridgeTwo SmithLimitBound SmithLimitCompare SmithLimitEdge SmithLimitMatch
lake env leanchecker -v SmithLimitModel SmithLimitNet SmithLimitSite SmithLimitSlope SmithLimitSurvival SmithLimitValue
lake env leanchecker -v GrowthBatchAverage GrowthBatchBalance GrowthBatchCompose GrowthBatchCube GrowthBatchInternal GrowthBatchIterate GrowthBatchLaw GrowthBatchMM
lake env leanchecker -v GrowthBatchProject GrowthBatchSign GrowthBatchSquare GrowthBatchStep GrowthBatchTransfer GrowthChain GrowthChainAvoid GrowthChainCharge
lake env leanchecker -v GrowthChainChoice GrowthChainCover GrowthChainFixed GrowthChainSelect GrowthChainWeight GrowthFold GrowthFoldCertificate GrowthFoldClip
lake env leanchecker -v GrowthFoldExponent GrowthFoldGap GrowthFoldTrace GrowthFoldWire SmithLiftAppend SmithLiftBoundary SmithLiftColumns SmithLiftCoordinates
lake env leanchecker -v SmithLiftCriterion SmithLiftExposed SmithLiftHomogeneous SmithLiftInvariant SmithLiftLeading SmithLiftMerge SmithLiftOne SmithLiftPolar
lake env leanchecker -v SmithLiftPower SmithLiftSample SmithLiftScalar SmithLiftSlice SmithPivotFlag SmithPivotFlagOptimal SmithReductionAlmost SmithReductionBasis
lake env leanchecker -v SmithReductionEdge SmithReductionGood SmithReductionIntegral SmithReductionMatch SmithReductionModel SmithReductionNet SmithReductionOrder SmithReductionPoint
lake env leanchecker -v SmithReductionPrice SmithReductionPrime SmithReductionSite SmithReductionUniform
lake env leanchecker -v GrowthFront GrowthFrontBudget GrowthFrontClip GrowthFrontCover GrowthFrontFixed GrowthFrontFlow GrowthFrontMatch GrowthFrontPair
lake env leanchecker -v GrowthFrontStep GrowthInternalBudget GrowthInternalConcentration GrowthInternalMixed GrowthInternalPhase GrowthInternalProfile GrowthInternalRank GrowthInternalSlice
lake env leanchecker -v GrowthInternalWeight GrowthLocal GrowthLocalSpread GrowthLocalTail SmithAdelicCompare SmithAdelicDiagonal SmithAdelicFee SmithAdelicInf
lake env leanchecker -v SmithScale SmithScaleEdge SmithScaleGauge SmithScaleLimit SmithScaleRate SmithSupport SmithSupportField SmithSupportInf
lake env leanchecker -v SmithWitnessAlternant SmithWitnessBallot SmithWitnessBasis SmithWitnessCriterion SmithWitnessDiagonal SmithWitnessEndpoint SmithWitnessFamily SmithWitnessField
lake env leanchecker -v SmithWitnessJoint SmithWitnessRows SmithWitnessShape SmithWitnessShear SmithWitnessSpan SmithWitnessStraight SmithWitnessTree
lake env leanchecker -v GrowthCompensate GrowthHollow GrowthHollowBand GrowthHollowBlocks GrowthHollowFlat GrowthHollowLift GrowthRouteAll GrowthRouteBatch
lake env leanchecker -v GrowthRouteBlock GrowthRouteCharge GrowthRouteChecksum GrowthRouteComplex GrowthRouteDigits GrowthRouteDirect GrowthRouteFourier GrowthRouteGram
lake env leanchecker -v GrowthRouteMatch GrowthRouteMixed GrowthRouteMixedPhase GrowthRouteMixedProbe GrowthRouteProbe GrowthRouteRank GrowthSpreadNext GrowthSpreadNextCommon
lake env leanchecker -v GrowthSpreadNextFrame GrowthSpreadNextRank GrowthSpreadNextTests SmithAllValues SmithCompress SmithCompressBonds SmithCompressTables SmithRealize
lake env leanchecker -v SmithTreeBound SmithTreeColumns SmithTreeInf SmithTreePrice SmithTreeProduct SmithWordAppend SmithWordBatch SmithWordCount
lake env leanchecker -v SmithWordCriterion SmithWordDetection SmithWordLeading SmithWordOrbit SmithWordRate SmithWordRigid SmithWordShape SmithWordSparse
lake env leanchecker -v GrowthRank GrowthExact GrowthCompact GrowthGap GrowthTranspose SmithGauge SmithGaugeSite SmithGaugeTime SmithGaugeNetwork SmithGaugeDense SmithGaugeExtension
lake env leanchecker -v GrowthAlignment GrowthAligned GrowthSpan GrowthCut GrowthSum GrowthError GrowthQuantitative GrowthRobust GrowthFrame GrowthProjection GrowthOverlap
lake env leanchecker -v SmithGaugeFinite SmithContraction SmithOrbit SmithCostBound SmithProduct
lake env leanchecker -v GrowthSpectral GrowthSpectralFrame GrowthWitness GrowthCaps GrowthLow GrowthRetain GrowthHigh GrowthSplit GrowthIndefinite GrowthCyclic GrowthLeg GrowthEnergy GrowthShuffle GrowthFinish GrowthAssembly GrowthPenalty SmithIdeal SmithRect SmithFilter SmithFilterRank SmithFilterTail
lake env leanchecker -v GrowthAlgorithm
lake env leanchecker -v GrowthDecompose GrowthIrredundant GrowthPositive GrowthGauge GrowthCommon GrowthCycle GrowthMetric GrowthBarrier GrowthDual GrowthDualExact GrowthDualTail GrowthDualObstruction GrowthDualSigns SmithFlag SmithFlagDual SmithFlagProduct SmithFlagSimple SmithOrder SmithOblique SmithCancel SmithFlagLimit SmithFlagIntegral SmithFlagRepeat SmithFlagRepeatModel SmithFlagRepeatLift SmithFlagRepeatProduct Certificates
lake env leanchecker -v GrowthDualMap GrowthEfficient GrowthEmbed GrowthEmbedBudget GrowthEmbedSigns GrowthExceptions GrowthGadget GrowthGadgetMM GrowthGadgetSharp GrowthHeavy \
  GrowthHeavyBound GrowthHeavyEmbed GrowthHeavyPrune GrowthHeavySigns GrowthHeavySpike GrowthPadding GrowthPrune GrowthPruneSigns GrowthRepair GrowthWeighted \
  SmithCertified SmithCertifiedAdd SmithCertifiedIff SmithCertifiedLocal SmithCertifiedProduct SmithCriterion SmithDescent SmithDescentGalois SmithDescentRow SmithNecessary \
  SmithNecessaryDef SmithNecessaryDense SmithNecessaryEdge SmithNecessaryLengths SmithPrepare SmithPreparedProduct SmithResidue SmithResidueEdge SmithResidueMean SmithResidueMinor \
  SmithResidueSite SmithUniformBond SmithUniformBondFace SmithUniformBondOblique SmithUniformExample SmithUniformOptimal SmithUniformPassive SmithUniformPassiveFace SmithUniformRigid Certificates
lake env leanchecker -v GrowthCycleEnergy GrowthMoment GrowthMomentFrame GrowthRaw GrowthSharedLift GrowthSharedNorm GrowthSharedRank GrowthSharedSigns \
  GrowthSharedTrade GrowthSharedUniversal GrowthShift GrowthSpread GrowthSpreadOblique GrowthTurn GrowthTurnCount GrowthTurnEfficient \
  GrowthTurnExcess GrowthTurnPolar GrowthTurnSaturation GrowthTurnSpectral GrowthTurnTail SmithCompactOrbit SmithControl SmithFullCuts \
  SmithProbe SmithSeparate SmithUltra SmithUltraClosed SmithUltraCompact SmithUltraCost SmithUltraGauge SmithUltraOrbit \
  SmithUltraPower SmithUltraProduct SmithUltraScale GrowthMixedTrace GrowthRestricted SmithFullStages GrowthSharedBlock Certificates
lake env leanchecker -v GrowthCross GrowthCrossBarrier GrowthCrossBase GrowthCrossCurve GrowthCrossExtension GrowthCrossPower GrowthCrossProtected \
  GrowthCrossStrassen GrowthCrossWeights GrowthEigen GrowthEigenBound GrowthEigenLocal GrowthEigenPeel \
  GrowthEigenPower GrowthFejer GrowthPowerTest SmithBoundary SmithCoordinates SmithFullProduct \
  SmithFullRange SmithIntrinsic SmithResponse SmithSeparate SmithTensorAlternant SmithTensorCanonical \
  SmithTensorDescent SmithTensorNetwork SmithTensorPair SmithTensorPower SmithTensorProduct SmithTensorSplit \
  SmithTensorWitness SmithUnique Certificates
```

With Elan installed, run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env lean Growth.lean
lake env lean Grid.lean
lake env lean Price.lean
lake env lean Ballot.lean
lake env lean WeightedFiltration.lean
lake env lean Routing.lean
lake env lean Compression.lean
lake env lean PathBalance.lean
lake env lean Recall.lean
lake env lean TreeSmith.lean
lake env lean Square.lean
lake env lean SquareRate.lean
lake env lean SquareBinary.lean
lake env lean SquareSelection.lean
lake env lean SquareFibre.lean
lake env lean SquareProjection.lean
lake env lean SquarePhase.lean
lake env lean SmithGap.lean
lake env lean SmithChart.lean
lake env lean SmithGaugeDense.lean
lake env lean SmithGaugeExtension.lean
lake env lean SmithEndpoints.lean
lake env lean SmithMixed.lean
```

The version files pin [Lean 4.34.1](https://github.com/openai/math/blob/main/lean/lean-toolchain) and [Mathlib `d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612), matching the [OpenAI math manifest](https://github.com/openai/math/blob/main/lean/lake-manifest.json). The modules can also be checked directly with Lean when the compiled dependencies are on `LEAN_PATH`. The axiom reports in these files use only `propext`, `Classical.choice` and `Quot.sound`. No external comparator run is claimed.
