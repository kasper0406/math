import SmithSquareTransfer
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! Spectral norm on the algebraic closure of the completion. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

theorem extend (A B : Type) [NontriviallyNormedField A] [CompleteSpace A]
    [IsUltrametricDist A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] :
    ∃ w : Valuation B ℝ≥0, ∀ x : A, (w (algebraMap A B x) : ℝ) = ‖x‖ := by
  let f := spectralMulAlgNorm A B
  let w : Valuation B ℝ≥0 := {
    toFun := fun x => ⟨f x,apply_nonneg f x⟩
    map_zero' := NNReal.eq (map_zero f)
    map_one' := NNReal.eq (map_one f)
    map_mul' := fun x y => NNReal.eq (map_mul f x y)
    map_add_le_max' := fun x y => NNReal.coe_le_coe.mp (isNonarchimedean_spectralNorm
      (K:=A) (L:=B) x y) }
  exact ⟨w,fun x => spectralNorm_extends x⟩

abbrev Closed (v : Valuation K ℝ≥0) := AlgebraicClosure (Hat v)

theorem closure (v : Valuation K ℝ≥0) (hv : v.IsNontrivial) :
    ∃ w : Valuation (Closed v) ℝ≥0,
      (∀ x, w (algebraMap (Hat v) (Closed v) x) = lifted v x) ∧ w.IsNontrivial := by
  obtain ⟨x,hx,hx'⟩ := hv.exists_val_nontrivial
  have hn : ∃ t, t ≠ 0 ∧ v t ≠ 1 :=
    ⟨x,by rintro rfl; exact hx (map_zero v),hx'⟩
  let := good v hn
  let := ultra v
  obtain ⟨w,hw⟩ := extend (Hat v) (Closed v)
  have he (y) : w (algebraMap (Hat v) (Closed v) y) = lifted v y := NNReal.eq (hw y)
  refine ⟨w,he,⟨algebraMap (Hat v) (Closed v) (eta v x),?_,?_⟩⟩
  · rwa [he,lift_eta]
  · rwa [he,lift_eta]

#print axioms closure

end
end SmithGauge.Square
