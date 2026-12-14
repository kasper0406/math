import SmithTreeBound

/-! The finite-place price as a function of the physical tensor, including
the bottom value at zero. Scaling conventions use natural logarithms. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

variable (F : (∀ x, Q x) → K) (w : E → ℝ) (l : ℝ)

open scoped Classical in
def treePrice : WithBot ℝ :=
  if F = 0 then ⊥ else ↑(l * treeInf v owner (fun e => l / w e) F)

theorem treePrice_zero :
    treePrice v owner (0 : (∀ x,Q x) → K) w l = ⊥ := by simp [treePrice]

theorem treePrice_nonzero (h : F ≠ 0) :
    treePrice v owner F w l = ↑(l * treeInf v owner (fun e => l / w e) F) := by
  simp [treePrice,h]

theorem TreeIncidence.envelope (h : TreeIncidence owner) (D : E → V → Bool)
    (hd : ∀ e, Separates owner e (D e)) (hw : ∀ e, 0 < w e) (hl : 0 < l)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ q, v (F q) ≤ v (F i)) :
    ↑(l * Real.log (v (F i))) ≤ treePrice v owner F w l ∧
    treePrice v owner F w l ≤ ↑(l * Real.log (v (F i)) +
      ∑ e, w e * Real.log (cutSizes F D e)) := by
  have hp (e) := div_pos hl (hw e)
  rw [treePrice_nonzero v owner F w l (fun he => hi (congrFun he _)),
    WithBot.coe_le_coe,WithBot.coe_le_coe]
  refine ⟨mul_le_mul_of_nonneg_left (h.lower v owner _ F hp i hi) hl.le,?_⟩
  apply (mul_le_mul_of_nonneg_left (h.upper v owner _ F D hd hp i hi hm) hl.le).trans
  rw [mul_add,mul_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun e _ => ?_
  field_simp [hl,(hw e)]


variable {P : V → Type} [∀ x, Fintype (P x)] (H : (∀ x, P x) → K)

theorem TreeIncidence.price_le (h : TreeIncidence owner)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l ≤
      treePrice v owner F w l + treePrice v owner H w l := by
  by_cases hf : F = 0
  · subst F
    have hu : physicalProduct (0 : (∀ x,Q x) → K) H = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct F (0 : (∀ x,P x) → K) = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hh : physicalProduct F H ≠ 0 := fun he =>
    mul_ne_zero hi hj (congrFun he (fun x => (i x,j x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,treePrice_nonzero _ _ _ _ _ hf,
    treePrice_nonzero _ _ _ _ _ hg,← WithBot.coe_add,WithBot.coe_le_coe,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.product_le v owner _ F H (fun e => div_pos hl (hw e))
    i j hi hj) hl.le

theorem TreeIncidence.price_eq [IsAlgClosed K] (h : TreeIncidence owner)
    (hdet : DetectionAtEnds owner) (hv : v.IsNontrivial)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l := by
  by_cases hf : F = 0
  · subst F
    have hu : physicalProduct (0 : (∀ x,Q x) → K) H = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct F (0 : (∀ x,P x) → K) = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hh : physicalProduct F H ≠ 0 := fun he =>
    mul_ne_zero hi hj (congrFun he (fun x => (i x,j x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,treePrice_nonzero _ _ _ _ _ hf,
    treePrice_nonzero _ _ _ _ _ hg,← WithBot.coe_add,← mul_add,
    h.product_eq v owner _ F H hdet hv (fun e => div_pos hl (hw e)) i j hi hj]

end
end SmithGauge
