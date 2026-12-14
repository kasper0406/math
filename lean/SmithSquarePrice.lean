import SmithSquareProduct

/-! Scale back by λ and take the bottom value at zero. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)

variable {P : V → Type} [∀ x,Fintype (P x)] (H : (∀ x,P x) → K)
    (j : ∀ x,P x) (hj : H j ≠ 0)

variable (b : E → ℝ) (l : ℝ) (hb : ∀ e, 0 < b e) (hl : 0 < l)

open scoped Classical in
def price : WithBot ℝ :=
  if F = 0 then ⊥ else ↑(l * regularized v owner (fun e => l / b e) F)

theorem zero : price v owner (0 : (∀ x,Q x) → K) b l = ⊥ := by simp [price]

include hφ h hb hl in
theorem base_change [Algebra.IsAlgebraic K L] :
    price v owner F b l = price w owner (fun x => algebraMap K L (F x)) b l := by
  by_cases hf : F = 0
  · subst F; simp [price,funext_iff]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have hn : (fun x => algebraMap K L (F x)) ≠ 0 :=
    fun ht => (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi (congrFun ht i)
  unfold price
  rw [ite_eq_right hf,ite_eq_right hn,algebraic v w hφ owner _ h
    (fun e => div_pos hl (hb e)) F i hi]

include h hb hl in
theorem add (hv : v.IsNontrivial) (ht : OverlapRanks owner F H ∨ DetectionAtEnds owner) :
    price v owner (physicalProduct F H) b l = price v owner F b l + price v owner H b l := by
  by_cases hf : F = 0
  · subst F
    have hu : physicalProduct (0 : (∀ x,Q x) → K) H = 0 := by ext; simp [physicalProduct]
    simp [hu,zero]
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct F (0 : (∀ x,P x) → K) = 0 := by ext; simp [physicalProduct]
    simp [hu,zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hu : physicalProduct F H ≠ 0 :=
    fun he => mul_ne_zero hi hj (congrFun he (fun x => (i x,j x)))
  have hp' (e) := div_pos hl (hb e)
  have he := ht.elim (overlap v owner _ h hp' F i hi H j hj hv)
    (detected v owner _ h hp' F i hi H j hj hv)
  unfold price
  rw [ite_eq_right hu,ite_eq_right hf,ite_eq_right hg,he,mul_add,WithBot.coe_add]

#print axioms base_change
#print axioms add

end
end SmithGauge.Square
