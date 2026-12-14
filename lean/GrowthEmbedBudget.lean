import GrowthEmbed

/-! The cutoff in the pointwise sufficient criterion is always inside
the obstructed interval for a subcubic budget in the specified range. -/

namespace GrowthEmbed
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (A B C : τ → Mat ι)

/-- Growth overhead is bounded by the number of additional labels. -/
theorem cost_sharp (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    ∑ t, ‖A' A t‖ * ‖B' B t‖ * ‖C' C t‖ ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + (Fintype.card (Full ι τ) : ℝ) -
        (Fintype.card τ : ℝ) := by
  have hm : ∑ t, ‖mask (A t)‖ * ‖B t‖ * ‖C t‖ ≤ ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
    refine sum_le_sum fun t _ => ?_
    gcongr
    exact mask_norm _
  have hq : 8*Signs.q ≤ 3 := by
    unfold Signs.q
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [A',B',C',Sum.elim_inl,Sum.elim_inr,signs_cost hr,
    oa,ob,oc,unit_norm,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold Full Signs.Labels
  simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hm,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

variable [DecidableEq τ]

/-- At the same cutoff used in GrowthDual.penalty_if, the distinguished
positive-weight coordinate has response at least 1/2. -/
theorem spike_budget (hid : ∑ t, term (A t) (B t) (C t) = 1) (R : ℝ)
    (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hR : (Fintype.card (Full ι τ) : ℝ) ≤ R)
    (hsmall : 2*R ≤ (Fintype.card (Option ι) : ℝ)^3) :
    1/2 ≤ filtered (A' A) (B' B) (C' C)
      (2*R/(Fintype.card (Option ι) : ℝ)^3) (Sum.inl none) () := by
  have hn : 0 < (Fintype.card (Option ι) : ℝ) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith
  have hn' : (Fintype.card (Option ι) : ℝ) ≤ 2*(Fintype.card ι : ℝ) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith
  have hb : (Fintype.card (Option ι) : ℝ)^2 ≤ (Fintype.card (Full ι τ) : ℝ) := by
    exact_mod_cast GrowthQuantitative.budget _ _ _ (exact_full A B C hid)
  apply spike A B C _ hr _ ((div_le_iff₀ (by positivity)).mpr (by simpa using hsmall))
  have hr' : 0 < (Fintype.card ι : ℝ) := by linarith
  rw [div_le_div_iff₀ hr' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg (Fintype.card (Option ι) : ℝ)),
    mul_le_mul_of_nonneg_right (hb.trans hR) hr'.le]

theorem obstruction (hid : ∑ t, term (A t) (B t) (C t) = 1) (R L : ℝ)
    (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hR : (Fintype.card (Full ι τ) : ℝ) ≤ R)
    (hsmall : 2*R ≤ (Fintype.card (Option ι) : ℝ)^3)
    (hl : 2 < L) :
    ¬ ∀ t, RCLike.re (filtered (A' A) (B' B) (C' C)
      (2*R/(Fintype.card (Option ι) : ℝ)^3) t ()) ≤ 1/L := by
  intro h
  have he := h (Sum.inl none)
  change filtered _ _ _ _ _ () ≤ 1/L at he
  have hh := (spike_budget A B C hid R hr hR hsmall).trans he
  rw [le_div_iff₀ (by linarith : 0 < L)] at hh
  linarith

#print axioms cost_sharp
#print axioms spike_budget
#print axioms obstruction
end
end GrowthEmbed
