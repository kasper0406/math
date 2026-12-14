import SmithSquareSpan

namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

include hφ in
theorem lies : (absolute w).LiesOver (absolute v) := by
  constructor
  ext x
  exact congrArg NNReal.toReal (hφ x)

variable [(absolute w).LiesOver (absolute v)]
local instance alg : Algebra (Hat v) (Hat w) :=
  AbsoluteValue.Completion.algebraOfLiesOver (absolute v) (absolute w)

theorem commute (x : K) :
    eta w (algebraMap K L x) = algebraMap (Hat v) (Hat w) (eta v x) := by
  change algebraMap L (Hat w) (algebraMap K L x) =
    algebraMap (Hat v) (Hat w) (algebraMap K (Hat v) x)
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

@[instance_reducible] def normed : NormedAlgebra (Hat v) (Hat w) where
  norm_smul_le x y := by
    have hu : Isometry (algebraMap (Hat v) (Hat w)) :=
      Completion.isometry_mapRingHom (WithAbs.isometry_map (absolute v) (absolute w))
    rw [Algebra.smul_def,norm_mul,hu.norm_map_of_map_zero (map_zero _) x]

theorem degree [FiniteDimensional K L] (hn : ∃ x : K, x ≠ 0 ∧ v x ≠ 1) :
    FiniteDimensional (Hat v) (Hat w) ∧ finrank (Hat v) (Hat w) ≤ finrank K L := by
  let := good v hn
  let := normed v w
  exact finite (eta v) (eta w) (commute v w) (dense w)

#print axioms degree
#print axioms commute

end
end SmithGauge.Square
