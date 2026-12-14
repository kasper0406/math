import GrowthCrossStrassen
import Mathlib.Tactic.LinearCombination

/-! The stressed family is linearly independent, has positive individual
trace signatures, and has bounded skew cost. Its mixed cancellation
is quadratic in its entire growth even though no two factors on
any leg are proportional. Common wire changes preserve this cost. -/
namespace GrowthCross.Example
open GrowthExact GrowthTurn GrowthGauge Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {δ : ℝ}

set_option maxHeartbeats 1500000 in
theorem independent_rule (h : Small δ) :
    LinearIndependent ℝ (fun i => term (A δ i) (B δ i) (C δ i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  have hold (j : Fin 6) : g (Sum.inr j) = 0 := by
    have hu := congrArg (fun Z : Matrix J J ℝ => Z (row j) (col j)) hg
    simpa [A,B,C,Matrix.sum_apply,private_D,private_old,mul_ite] using hu
  simp only [hold,zero_smul,sum_const_zero,add_zero] at hg
  let c (i : Fin 4) := g (Sum.inl i) * w δ i
  have h₀ : ∑ i, c i = 0 := by
    simpa [Matrix.sum_apply,term_apply,A,B,C,D,c] using
      congrArg (fun Z : Matrix J J ℝ => Z (1,1,1) (1,1,1)) hg
  have h₁ : ∑ i, c i * b (node δ i) = 0 := by
    simpa [Matrix.sum_apply,term_apply,A,B,C,D,c,mul_assoc] using
      congrArg (fun Z : Matrix J J ℝ => Z (1,1,0) (0,1,1)) hg
  have h₂ : ∑ i, c i * (b (node δ i))^2 = 0 := by
    simpa [Matrix.sum_apply,term_apply,A,B,C,D,c,mul_assoc,sq] using
      congrArg (fun Z : Matrix J J ℝ => Z (1,0,0) (0,1,0)) hg
  have h₃ : ∑ i, c i * a (node δ i) * (b (node δ i))^2 = 0 := by
    simpa [Matrix.sum_apply,term_apply,A,B,C,D,c,mul_assoc,sq] using
      congrArg (fun Z : Matrix J J ℝ => Z (0,0,0) (0,0,0)) hg
  have hm : ∀ k : Fin (Fintype.card (Fin 4)), ∑ i, c i * node δ i ^ (k : ℕ) = 0 := by
    change ∀ k : Fin 4, _
    norm_num [a,b,L,Fin.sum_univ_succ] at h₀ h₁ h₂ h₃
    intro k
    fin_cases k <;> norm_num [Fin.sum_univ_succ]
    · exact h₀
    · linear_combination 3*h₀-3*h₁
    · linear_combination 9*h₀-18*h₁+9*h₂
    · linear_combination 27*h₀-81*h₁+(81-945/39)*h₂-(108/39)*h₃
  rintro (i|j)
  · exact (mul_eq_zero.mp (moments (node_inj h) c hm i)).resolve_right (w_ne h i)
  · exact hold j

theorem skew_fixed (δ : ℝ) : skewCost (A δ) (B δ) (C δ) = 4 := by
  have he (i : Fin 4) : (cycle (A δ) (B δ) (C δ) (.inl i))ᴴ =
      cycle (A δ) (B δ) (C δ) (.inl i) := by
    simp [cycle,A,B,C,D]
  rw [skewCost,Fintype.sum_sum_type]
  simp only [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero,zero_add]
  norm_num [A,B,C,cycle,old,next,last,rotate,GrowthAlignment.rowSquare,Fin.sum_univ_succ,
    Matrix.mul_apply]

theorem trace_bound (h : Small δ) (i : I) : (cycle (A δ) (B δ) (C δ) i).trace ≤ 8 := by
  have ht : ∑ j, (cycle (A δ) (B δ) (C δ) j).trace = 8 := by
    have he := congrArg Matrix.trace (exact_rule h)
    simp only [trace_sum,term_trace,trace_one] at he
    simp only [cycle]
    conv_lhs => arg 2; ext j; rw [trace_mul_comm]
    simpa using he
  rw [← ht]
  exact single_le_sum (fun j _ => (positive h j).le) (mem_univ i)

/-- Re-scale the mixed lower bound by the observed growth. -/
theorem quadratic (h : Small δ) :
    (∑ i, growth (A δ i) (B δ i) (C δ i)) ^ 2 ≤
      75000^2 * cancellation (A δ) (B δ) (C δ) := by
  have hg := pow_le_pow_left₀ (mul_nonneg h.pos.le
    (sum_nonneg (fun _ _ => by unfold growth; positivity))) (growth_cap h) 2
  rw [mul_pow] at hg
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  apply hg.trans
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by norm_num) (mixed h)

theorem hostile (h : Small δ) :
    (∑ i, term (A δ i) (B δ i) (C δ i) = 1) ∧
    LinearIndependent ℝ (fun i => term (A δ i) (B δ i) (C δ i)) ∧
    Simple (A δ) ∧ Simple (B δ) ∧ Simple (C δ) ∧
    (∀ i, 0 < (cycle (A δ) (B δ) (C δ) i).trace ∧
      (cycle (A δ) (B δ) (C δ) i).trace ≤ 8) ∧
    skewCost (A δ) (B δ) (C δ) = 4 ∧
    δ * (∑ i, growth (A δ i) (B δ i) (C δ i)) ≤ 75000 ∧
    1 ≤ δ^2 * cancellation (A δ) (B δ) (C δ) ∧
    (∑ i, growth (A δ i) (B δ i) (C δ i)) ^ 2 ≤
      75000^2 * cancellation (A δ) (B δ) (C δ) := by
  obtain ⟨ha,hb,hc⟩ := simple h
  exact ⟨exact_rule h,independent_rule h,ha,hb,hc,fun i => ⟨positive h i,trace_bound h i⟩,
    skew_fixed δ,growth_cap h,mixed h,quadratic h⟩

#print axioms hostile
end
end GrowthCross.Example
