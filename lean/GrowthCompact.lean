import GrowthExact
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace GrowthExact
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
abbrev Triple (ι 𝕜 : Type*) := Matrix ι ι 𝕜 × Matrix ι ι 𝕜 × Matrix ι ι 𝕜

/-- Rebalance one summand without changing its cost or coefficients. -/
theorem balanced (A B C : Matrix ι ι 𝕜) :
    ∃ x : Triple ι 𝕜, term x.1 x.2.1 x.2.2 = term A B C ∧
        growth x.1 x.2.1 x.2.2 = growth A B C ∧ ‖x‖ ≤ max (growth A B C) 1 := by
  by_cases ha : A = 0
  · subst A
    exact ⟨0, by ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply], by simp [growth], by simp [growth]⟩
  by_cases hb : B = 0
  · subst B
    exact ⟨0, by ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply], by simp [growth], by simp [growth]⟩
  by_cases hc : C = 0
  · subst C
    exact ⟨0, by ext ⟨i,j,k⟩ ⟨l,m,n⟩; simp [term_apply], by simp [growth], by simp [growth]⟩
  have hn : 0 ≤ growth A B C :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have he : ‖(growth A B C : 𝕜) • unitFactor A‖ = growth A B C := by
    rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg hn,unit_norm A ha,mul_one]
  refine ⟨((growth A B C : 𝕜) • unitFactor A, unitFactor B, unitFactor C), ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (rescale A B C ha hb hc)
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    simp only [term_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · change ‖(growth A B C : 𝕜) • unitFactor A‖ * ‖unitFactor B‖ * ‖unitFactor C‖ = _
    rw [he, unit_norm B hb, unit_norm C hc, mul_one, mul_one]
  · simp only [Prod.norm_def,he,unit_norm B hb,unit_norm C hc,max_self,le_refl]

def deviation (f : τ → Triple ι 𝕜) :=
  max ‖(∑ t, term (f t).1 (f t).2.1 (f t).2.2) - 1‖
      ((∑ t, growth (f t).1 (f t).2.1 (f t).2.2) - (Fintype.card ι : ℝ)^3)

theorem deviation_continuous : Continuous (deviation (ι := ι) (τ := τ) (𝕜 := 𝕜)) := by
  apply Continuous.max
  · apply Continuous.norm
    apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    intro t _
    apply continuous_matrix
    rintro ⟨i,j,k⟩ ⟨l,m,n⟩
    simp only [term_apply]
    fun_prop
  · apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    intro t _
    unfold growth
    fun_prop

theorem deviation_pos (hr : Fintype.card τ < Fintype.card ι ^ 3)
    (f : τ → Triple ι 𝕜) : 0 < deviation f := by
  by_contra! h
  obtain ⟨ht,hg⟩ := max_le_iff.mp h
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp ht)
  exact (strict (fun t => (f t).1) (fun t => (f t).2.1) (fun t => (f t).2.2)
    he hr).not_ge (sub_nonpos.mp hg)

/-- For fixed size and product count below n³, even sufficiently accurate
approximation forces strictly more than classical growth, uniformly in the
coefficients. The radius is existential and need not be uniform in n or τ. -/
theorem robust (𝕜 : Type*) [RCLike 𝕜] (ι τ : Type*) [Fintype ι] [DecidableEq ι] [Fintype τ]
    (hr : Fintype.card τ < Fintype.card ι ^ 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A B C : τ → Matrix ι ι 𝕜),
      ‖(∑ t, term (A t) (B t) (C t)) - 1‖ ≤ ε →
      (Fintype.card ι : ℝ)^3 + ε < ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  let N := (Fintype.card ι : ℝ)^3
  have hn : 0 ≤ N := pow_nonneg (Nat.cast_nonneg _) _
  let : ProperSpace (τ → Triple ι 𝕜) := FiniteDimensional.proper 𝕜 _
  have compact := isCompact_closedBall (0 : τ → Triple ι 𝕜) (N + 1)
  have nonempty : (Metric.closedBall (0 : τ → Triple ι 𝕜) (N + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨z, _, hmin⟩ := compact.exists_isMinOn nonempty deviation_continuous.continuousOn
  have hz := deviation_pos hr z
  let ε := min 1 (deviation z / 2)
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε < deviation z := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε, lt_min zero_lt_one (half_pos hz), ?_⟩
  intro A B C herr
  by_contra! hcost
  change ∑ t, growth (A t) (B t) (C t) ≤ N + ε at hcost
  choose x hterm hg hx using fun t => balanced (A t) (B t) (C t)
  have hmem : x ∈ Metric.closedBall (0 : τ → Triple ι 𝕜) (N + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro t
    apply (hx t).trans
    have hpos (i : τ) : 0 ≤ growth (A i) (B i) (C i) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    have hle := single_le_sum (s := univ) (fun i _ => hpos i) (mem_univ t)
    exact max_le (hle.trans (hcost.trans (by linarith))) (by linarith)
  have hsmall : deviation x ≤ ε := by
    unfold deviation
    simp only [hterm,hg]
    exact max_le herr (sub_le_iff_le_add'.mpr hcost)
  exact h2.not_ge ((hmin hmem).trans hsmall)

#print axioms balanced
#print axioms deviation_continuous
#print axioms robust
end
end GrowthExact
