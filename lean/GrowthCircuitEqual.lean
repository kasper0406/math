import GrowthCircuitDense

/-! Splitting heavy summands into repeated pairs of phases makes
all weights identical at a constant factor cost. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
  {w : A → ℝ} {F G K : A → Matrix H H ℂ}

omit [Fintype H] in
theorem Dense.one [Nonempty H] (hd : Dense w F G K) : 1 ≤ ∑ t, w t := by
  obtain ⟨hw,hf,hg,hk,he⟩ := hd
  obtain ⟨i⟩ := ‹Nonempty H›
  have hh := congrArg (fun M => M (i,i,i) (i,i,i)) he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,Matrix.one_apply_eq] at hh
  have ht := norm_sum_le univ (fun t => (w t : ℂ) * (F t i i * (G t i i * K t i i)))
  rw [hh,norm_one] at ht
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw _),hf,hg,hk,mul_one] using ht

theorem distribute (w : A → ℝ) (hw : ∀ t, 0 ≤ w t) (h : 0 < ∑ t, w t) :
    ∃ (m : A → ℕ) (b : ℝ), 0 < b ∧ (∀ t, 0 < m t) ∧ (∀ t, w t ≤ (m t:ℝ)*b) ∧
      (∑ t, m t) ≤ 2 * Fintype.card A ∧ (∑ t, (m t:ℝ)) * b ≤ 2 * ∑ t, w t := by
  have he : Nonempty A := by
    by_contra! h0
    simp at h
  let W := ∑ t, w t
  let b := W / (Fintype.card A : ℝ)
  have hc : 0 < (Fintype.card A : ℝ) := by positivity
  have hb : 0 < b := div_pos h hc
  let m t := ⌊w t / b⌋₊+1
  have hu (t) : (m t:ℝ) ≤ w t / b + 1 := by
    unfold m
    push_cast
    exact add_le_add_left (Nat.floor_le (div_nonneg (hw _) hb.le)) _
  have hm : (∑ t, (m t:ℝ)) ≤ 2 * (Fintype.card A : ℝ) := by
    apply (sum_le_sum (fun t _ => hu t)).trans
    rw [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change W / (W / (Fintype.card A : ℝ)) + _ ≤ _
    have hz : W ≠ 0 := h.ne'
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hz]
    linarith
  refine ⟨m,b,hb,fun t => Nat.succ_pos _,?_,?_,?_⟩
  · intro t
    rw [← div_le_iff₀ hb]
    unfold m
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · exact_mod_cast hm
  · apply (mul_le_mul_of_nonneg_right hm hb.le).trans
    rw [mul_assoc,show (Fintype.card A : ℝ) * b = W by unfold b; field_simp]

abbrev Pool (m : A → ℕ) := Σ a, Fin (m a) × Bool

theorem pool_card (m : A → ℕ) : Fintype.card (Pool m) = (∑ t, m t)*2 := by
  simp [Pool,Fintype.card_sigma,sum_mul]

omit [Fintype H] in
theorem Dense.equal [Nonempty H] (hd : Dense w F G K) :
    ∃ (m : A → ℕ) (a : ℝ) (X Y Z : Pool m → Matrix H H ℂ),
      0 < a ∧ Fintype.card (Pool m) ≤ 4 * Fintype.card A ∧
      Dense (fun _ => a) X Y Z ∧ Fintype.card (Pool m) * a ≤ 2 * ∑ t, w t := by
  obtain ⟨m,b,hb,hm,hu,hc,hw⟩ := distribute w hd.1 (zero_lt_one.trans_le hd.one)
  have hl (t) : |w t / (m t:ℝ)| ≤ b := by
    have hz : 0 < (m t:ℝ) := by exact_mod_cast hm t
    rw [abs_of_nonneg (div_nonneg (hd.1 t) hz.le),div_le_iff₀ hz,mul_comm]
    exact hu t
  let α (t : A) (s : Bool) := sides (w t / (m t:ℝ)) b s
  let X (s : Pool m) := α s.1 s.2.2 • F s.1
  let Y (s : Pool m) := G s.1
  let Z (s : Pool m) := K s.1
  obtain ⟨_,hf,hg,hk,he⟩ := hd
  refine ⟨m,b/2,X,Y,Z,by positivity,?_,⟨fun _ => by positivity,?_,
    fun s => hg s.1,fun s => hk s.1,?_⟩,?_⟩
  · rw [pool_card]; omega
  · intro s i j
    unfold X
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,hf,mul_one]
    exact sides_norm (hl _) _
  · rw [← he,Fintype.sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    have ha : ∑ r : Bool, (b:ℂ)/2 * α t r = (w t / (m t:ℝ) : ℝ) := avg (hl t)
    have hz : (m t:ℂ) ≠ 0 := by exact_mod_cast (hm t).ne'
    ext ⟨i,j,k⟩ ⟨l,u,v⟩ : 1
    simp only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      term_apply,X,Y,Z,← mul_assoc,Complex.ofReal_div,Complex.ofReal_ofNat,← sum_mul,ha,
      Complex.ofReal_natCast,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · rw [pool_card,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
    exact le_trans (le_of_eq (by ring)) hw

#print axioms Dense.equal
end
end GrowthCircuit
