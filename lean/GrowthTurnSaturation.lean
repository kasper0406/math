import GrowthTurnPolar

/-! A trace-distribution inequality and a supercubic penalty at equality
in the single-factor rank sum. No flat-spectrum assumption is made. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem score_ineq {I : Type*} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, y i=0 → x i=0) :
    (∑ i, x i)^3 ≤ (∑ i, x i / y i)^2 * ∑ i, y i ^ 2 := by
  have he (i : I) : Real.sqrt (x i/y i) * Real.sqrt (x i*y i) = x i := by
    by_cases h : y i = 0
    · simp [hz i h]
    rw [← Real.sqrt_mul (div_nonneg (hx i) (hy i)),
      show x i/y i * (x i*y i) = x i^2 by field_simp, Real.sqrt_sq (hx i)]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i/y i))
    (fun i => Real.sqrt (x i*y i))
  have hdiv (i : I) := div_nonneg (hx i) (hy i)
  have hmul (i : I) := mul_nonneg (hx i) (hy i)
  simp only [he, Real.sq_sqrt (hdiv _),Real.sq_sqrt (hmul _)] at hc
  have hn := sum_nonneg (s:=univ) (fun i _ => hx i)
  rcases hn.eq_or_lt with hzero|hp
  · rw [← hzero,zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := pow_le_pow_left₀ (sq_nonneg _) hc 2
  rw [mul_pow] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq univ x y
  have h3 : ∑ i, x i^2 ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by nlinarith only [hx i,hx' i]
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (sum_nonneg fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ hp
  linarith only [h1,mul_le_mul_of_nonneg_left h4 (sq_nonneg (∑ i, x i/y i))]

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
variable (A B C : τ → Matrix ι ι 𝕜)

/-- The total positive trace clipped at one is small for simultaneous
small growth and small product count. This uses no exactness. -/
theorem score_bound :
    (∑ t, ∑ i, score (A t) (B t) (C t) i)^3 ≤
      (∑ t, weights A B C t)^2 * Fintype.card τ := by
  have h := score_ineq (fun z : τ × ι => score (A z.1) (B z.1) (C z.1) z.2)
    (fun z => sigma (A z.1) z.2) (fun _ => score_nonneg _ _ _ _)
    (fun _ => min_le_left _ _) (fun _ => sigma_nonneg _ _) (fun _ => score_zero _ _ _ _)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  refine h.trans (mul_le_mul (pow_le_pow_left₀ ?_ ?_ _) ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      div_nonneg (score_nonneg _ _ _ _) (sigma_nonneg _ _)
  · exact sum_le_sum fun t _ => score_cost (A t) (B t) (C t)
  · simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) (fun t _ => sigma_sum (A t))

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)
include hid

theorem score_full (he : ∑ t, (A t).rank = Fintype.card ι ^ 3) :
    ∑ t, ∑ i, score (A t) (B t) (C t) i = (Fintype.card ι : ℝ)^3 := by
  have hh (t : τ) (i : ι) : score (A t) (B t) (C t) i =
      if sigma (A t) i ≠ 0 then 1 else 0 := by
    split
    · next hi => simp [score,gain_one A B C hid he t i hi]
    · next hi => exact score_zero _ _ _ _ (not_ne_iff.mp hi)
  have hc := congrArg (fun m : ℕ => (m:ℝ)) he
  simp only [rank_eq,Nat.cast_sum,Nat.cast_pow] at hc
  simpa only [hh,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using hc

/-- At the minimum possible total rank on any one leg, the growth
is at least n^(9/2) divided by the square root of the product count. -/
theorem saturated (he : ∑ t, (A t).rank = Fintype.card ι ^ 3) :
    (Fintype.card ι : ℝ)^9 ≤ (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖)^2 * Fintype.card τ := by
  have h := score_bound A B C
  rw [score_full A B C hid he,← pow_mul] at h
  exact h

theorem trace_excess :
    (Fintype.card ι : ℝ)^3 ≤ (∑ t, ∑ i, score (A t) (B t) (C t) i) +
      ∑ t, ∑ i, max 0 (gain (A t) (B t) (C t) i - 1) := by
  have h := congrArg (fun Z => RCLike.re Z.trace) (resolution A B C
    (fun t => a (A t)) (fun t => c (A t)) hid (fun t => expansion (A t)))
  simp only [Matrix.trace_sum,map_sum,Fintype.sum_prod_type,signed_mass,trace_one,
    RCLike.natCast_re] at h
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul] at h
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq (by unfold gain; linarith only [h] :
    (Fintype.card ι : ℝ)^3 = ∑ t, ∑ i, gain (A t) (B t) (C t) i)) ?_
  refine sum_le_sum fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold score
  generalize gain (A t) (B t) (C t) i = x
  rcases le_total x 1 with h|h
  · rw [min_eq_right (max_le zero_le_one h)]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
  · rw [min_eq_left (h.trans (le_max_right _ _))]
    linarith only [le_max_right (0:ℝ) (x-1)]

#print axioms score_bound
#print axioms saturated
#print axioms trace_excess
end
end GrowthTurn
