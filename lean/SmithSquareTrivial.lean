import SmithSquareUniform
import Mathlib.RingTheory.Valuation.Integral

/-! Trivial valuations give bounded coefficient maps directly. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

include hφ in
theorem trivial_value [Algebra.IsAlgebraic K L] (hv : ¬v.IsNontrivial) (x : L) (hx : x ≠ 0) :
    w x = 1 := by
  let f : K →+* w.integer := (algebraMap K L).codRestrict w.integer fun a => by
    change w (algebraMap K L a) ≤ 1
    rw [hφ]
    by_contra! h
    exact hv ⟨a,(zero_lt_one.trans h).ne',h.ne'⟩
  let := f.toAlgebra
  let : IsScalarTower K w.integer L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht (y : L) : w y ≤ 1 :=
    (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp
      (IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R:=K) y))
  have hs := ht (x⁻¹)
  rw [map_inv₀] at hs
  exact le_antisymm (ht x) ((inv_le_one₀ (w.pos_iff.mpr hx)).mp hs)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

include hφ h hp in
theorem all_fields [FiniteDimensional K L] :
    ∃ C : ℝ, ∀ {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
      (i : ∀ x,Q x), F i ≠ 0 →
      treeInf v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) + C := by
  by_cases hv : v.IsNontrivial
  · exact uniform v w hφ owner p h hp hv
  let := h.inhabited
  have hb (i) (x : L) :
      (v ((finBasis K L).coord i x) : ℝ) ≤ Real.exp 0 * w x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [trivial_value v w hφ hv x hx,Real.exp_zero,one_mul]
    apply NNReal.coe_le_coe.mpr
    by_contra! hh
    exact hv ⟨_,(zero_lt_one.trans hh).ne',hh.ne'⟩
  obtain ⟨R⟩ := Descent.bounded (V:=V) (E:=E) v w (finBasis K L) 0 hb
  exact ⟨R.tax p,fun F i hi => R.bound owner p h hp F i hi⟩

#print axioms all_fields

end
end SmithGauge.Square
