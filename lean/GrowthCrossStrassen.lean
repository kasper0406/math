import GrowthCrossWeights

/-! A ten-product exact family for side two. The parameter stays
strictly positive. No proportional factors occur on any leg. -/
namespace GrowthCross.Example
open GrowthExact GrowthTurn Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

def A (δ : ℝ) : I → M :=
  Sum.elim (fun i => w δ i • D (a (node δ i))) old

def B (δ : ℝ) : I → M :=
  Sum.elim (fun i => D (b (node δ i))) next

def C (δ : ℝ) : I → M :=
  Sum.elim (fun i => D (b (node δ i))) last

def line (c : ℝ) : Path (Fin 2) ℝ :=
  diagonal ![1 - Polynomial.C c * Polynomial.X,1]

theorem line_degree (c : ℝ) : degrees (line c) 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [line]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp)))

theorem line_at (c t : ℝ) : sample (line c) t = D (L c t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sample,line,L,D]

theorem line_zero (c : ℝ) : sample (line c) 0 = 1 := by
  rw [line_at]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L,D]

variable {δ : ℝ}

theorem exact_rule (h : Small δ) :
    ∑ i, term (A δ i) (B δ i) (C δ i) = 1 := by
  have he := replacement old next last (node_inj h) (by decide : 3*1 < Fintype.card (Fin 4))
    (line_degree (13/4)) (line_degree (1/3)) (line_degree (1/3)) (by
      rw [line_zero,line_zero]; exact strassen)
  simp only [line_at] at he
  exact he

theorem simple (h : Small δ) : Simple (A δ) ∧ Simple (B δ) ∧ Simple (C δ) := by
  have ha : Function.Injective (fun i => a (node δ i)) := by
    intro i j he
    apply node_inj h
    simp [a,L] at he
    linarith
  have hb : Function.Injective (fun i => b (node δ i)) := by
    intro i j he
    apply node_inj h
    simp [b,L] at he
    linarith
  have hz (i) := (node_bounds h i).2.2.2
  refine ⟨D_simple (w δ) _ (w_ne h) ha (fun i => (node_bounds h i).2.2.1) id
    Function.injective_id,?_,?_⟩
  · have hh := D_simple (fun _ => 1) _ (by simp) hb hz rotate rotate_inj
    simp only [one_smul] at hh
    exact hh
  · have hh := D_simple (fun _ => 1) _ (by simp) hb hz (rotate ∘ rotate)
      (rotate_inj.comp rotate_inj)
    simp only [one_smul] at hh
    exact hh

theorem positive (h : Small δ) (i : I) :
    0 < (cycle (A δ) (B δ) (C δ) i).trace := by
  rcases i with i|i
  · simp only [cycle,A,B,C,Sum.elim_inl,Matrix.mul_smul,trace_smul,smul_eq_mul,D_mul,D_trace]
    simpa only [q,sq,mul_comm,mul_left_comm,mul_assoc] using weighted_trace h i
  · change 0 < (next i * last i * old i).trace
    rw [old_trace]; exact zero_lt_one

theorem growth_cap (h : Small δ) :
    δ * (∑ i, growth (A δ i) (B δ i) (C δ i)) ≤ 75000 := by
  have hd := h.pos
  have hc := h.cap
  have hw (i : Fin 4) :
      δ * growth (A δ (.inl i)) (B δ (.inl i)) (C δ (.inl i)) ≤ 2*21*21*21 := by
    simp only [growth,A,B,C,Sum.elim_inl,norm_smul,Real.norm_eq_abs]
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    have h₁ := D_norm _ (a_bound h i)
    have h₂ := D_norm _ (b_bound h i)
    have h₃ := w_bound h i
    gcongr
  rw [Fintype.sum_sum_type,mul_add,Finset.mul_sum]
  apply le_trans (add_le_add (sum_le_sum (fun i _ => hw i))
    (mul_le_mul hc (sum_le_sum (s := univ) (fun i _ => old_cap i))
      (sum_nonneg (fun _ _ => by unfold growth; positivity)) (by norm_num)))
  norm_num

theorem mixed (h : Small δ) :
    1 ≤ δ^2 * cancellation (A δ) (B δ) (C δ) := by
  have hp := pair_cost (A δ) (B δ) (C δ)
    (s := .inl 0) (t := .inl 1) (by decide)
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have he : crossing (A δ) (B δ) (C δ) (.inl 0) (.inl 1) =
      w δ 0 * w δ 1 * (q (node δ 0) * q (node δ 1) + 1) := by
    simp only [crossing,A,B,C,Sum.elim_inl,Matrix.mul_smul,Matrix.smul_mul,D_mul,
      trace_smul,smul_eq_mul,D_trace,RCLike.re_to_real,q]
    ring
  rw [he,show δ^2 * -(w δ 0 * w δ 1 * (q (node δ 0) * q (node δ 1) + 1)) =
    δ * w δ 0 * (δ * -w δ 1) * (q (node δ 0) * q (node δ 1) + 1) by ring]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (w_zero_bound h).1 (w_one_bound h).1)
    (le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos
      (q_neg h).1.le (q_neg h).2.le))

#print axioms exact_rule
#print axioms simple
#print axioms positive
#print axioms growth_cap
#print axioms mixed
end
end GrowthCross.Example
