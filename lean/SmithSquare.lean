import SmithWeakTree
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Completing a real-valued nonarchimedean absolute value. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable (v : Valuation K ℝ≥0)

abbrev Hat := (absolute v).Completion

def eta : K →+* Hat v := algebraMap K (Hat v)

theorem eta_norm (x : K) : ‖eta v x‖ = (v x : ℝ) :=
  Completion.norm_coe (WithAbs.toAbs (absolute v) x)

theorem dense : DenseRange (eta v) := by
  intro x
  apply closure_mono _ (Completion.denseRange_coe x)
  rintro _ ⟨y,rfl⟩
  exact ⟨y.ofAbs,rfl⟩

theorem ultra : IsUltrametricDist (Hat v) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one (R:=Hat v) ?_
  intro m
  rw [← map_natCast (eta v),eta_norm]
  suffices v (m:K) ≤ 1 from NNReal.coe_le_coe.mpr this
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (map_one v).le)

def lifted : Valuation (Hat v) ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := by
    let := ultra v
    exact NNReal.coe_le_coe.mp (IsUltrametricDist.norm_add_le_max x y)

theorem lift_eta (x : K) : lifted v (eta v x) = v x := NNReal.eq (eta_norm v x)

theorem image : DenseImage (lifted v) (eta v) := by
  intro x ε hε
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp (dense v) x ε hε
  rw [dist_comm,dist_eq_norm] at ha
  exact ⟨a,ha⟩

@[instance_reducible] def good (hn : ∃ x : K, x ≠ 0 ∧ v x ≠ 1) : NontriviallyNormedField (Hat v) := by
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨x,hx,hv⟩ := hn
  exact ⟨eta v x,(map_ne_zero_iff _ (eta v).injective).mpr hx,
    by rw [eta_norm]; exact fun h => hv (NNReal.eq h)⟩

#print axioms lift_eta
#print axioms image

end
end SmithGauge.Square
