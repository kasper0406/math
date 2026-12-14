import SmithTreePrice

/-! Exact invariance of a gauge modulo an open congruence subgroup. -/

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable (v : Valuation K ℝ≥0) {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

theorem near_one (A : M) (h : ∀ i j, v ((A-1) i j) < 1) :
    ∃ U : Gauge v.valuationSubring n, (iso v U).val = A := by
  let B : Matrix (Fin n) (Fin n) v.valuationSubring :=
    of fun i j => ⟨(A-1) i j,(h i j).le⟩
  let ρ := residue v.valuationSubring
  have he : ρ.mapMatrix B = 0 := by
    ext i j : 1
    change ρ (B i j) = 0
    rw [show ρ = _ from rfl,residue_eq_zero_iff,v.mem_maximalIdeal_iff]
    exact h i j
  have hu : IsUnit (B+1) := by
    rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,map_add,he,
      map_one,zero_add,det_one]
    exact one_ne_zero
  obtain ⟨U,hU⟩ := hu
  refine ⟨U,?_⟩
  change v.valuationSubring.subtype.mapMatrix U.val = A
  rw [hU,map_add,map_one]
  exact sub_add_cancel A 1

def radius (G : Gauge K n) : ℝ :=
  (1 + ∑ i, ∑ j, (v (G.inv i j) : ℝ))⁻¹

theorem positive (G : Gauge K n) : 0 < radius v G := by unfold radius; positivity

theorem near (G : Gauge K n) (B : M)
    (h : ∀ i j, (v (B i j - G.val i j) : ℝ) < radius v G) :
    ∃ U : Gauge v.valuationSubring n, (iso v U * G).val = B := by
  have he (i j) : v ((B*G.inv-1) i j) < 1 := by
    rw [show B * G.inv - 1 = (B - G.val)*G.inv by rw [Matrix.sub_mul,G.val_inv],Matrix.mul_apply]
    apply v.map_sum_lt' zero_lt_one
    intro k _
    rw [Matrix.sub_apply,map_mul]
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_mul,NNReal.coe_one]
    let d := ∑ a, ∑ b, (v (G.inv a b) : ℝ)
    have hd : 0 ≤ d := by unfold d; positivity
    have hu : (v (G.inv k j) : ℝ) ≤ d :=
      (single_le_sum (f:=fun a => (v (G.inv k a) : ℝ)) (by intros; positivity)
        (mem_univ j)).trans (single_le_sum (f:=fun a => ∑ b, (v (G.inv a b) : ℝ))
        (by intros; positivity) (mem_univ k))
    have hh := mul_lt_mul_of_pos_right (h i k) (show 0 < 1 + d by positivity)
    rw [show radius v G = (1+d)⁻¹ from rfl,inv_mul_cancel₀ (by positivity)] at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu.trans (by linarith)) (by positivity)) hh
  obtain ⟨U,hu⟩ := near_one v _ he
  exact ⟨U,by rw [Units.val_mul,hu,Matrix.mul_assoc,G.inv_val,Matrix.mul_one]⟩

#print axioms near

end
end SmithGauge.Weak
