import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted aggregation and an explicit numerical penalty. -/
namespace GrowthSum
open Finset
noncomputable section

/-- Combine the per-term estimate with the weighted trace identity. -/
theorem aggregate {τ : Type*} [Fintype τ] (n R N err : ℝ) (g v u : τ → ℝ)
    (hn : 0 ≤ n) (_hr : 0 ≤ R) (hg : ∀ t, 0 ≤ g t) (hv : ∀ t, v t ≤ 1)
    (hs : ∑ t, g t * v t = N) (hlo : N - R - err ≤ ∑ t, g t * u t)
    (hu : ∀ t, u t ≤ 3 * Real.sqrt n * Real.sqrt (2*(1-v t)) +
        (6+Real.sqrt (12*R))*(1-v t)) :
    N - R - err ≤ 3 * Real.sqrt (2*n*(∑ t, g t)*((∑ t, g t)-N)) +
        (6+Real.sqrt (12*R))*((∑ t, g t)-N) := by
  let f := fun t => Real.sqrt (g t)
  let a := fun t => f t * Real.sqrt n * Real.sqrt (2 * (1 - v t))
  have hd : ∑ t, g t * (1 - v t) = (∑ t, g t) - N := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
  have hf (t) : f t ^ 2 = g t := Real.sq_sqrt (hg t)
  have ha (t) : a t ^ 2 = 2 * n * (g t * (1 - v t)) := by
    have h : 0 ≤ 2 * (1 - v t) := mul_nonneg (by norm_num) (sub_nonneg.mpr (hv t))
    unfold a
    rw [mul_pow, mul_pow, hf, Real.sq_sqrt hn, Real.sq_sqrt h]
    ring
  have hc : ∑ t, f t * a t ≤ Real.sqrt (2*n*(∑ t, g t)*((∑ t, g t)-N)) := by
    apply Real.le_sqrt_of_sq_le
    apply (sum_mul_sq_le_sq_mul_sq univ f a).trans
    simp only [hf, ha, ← mul_sum, hd]
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ t, g t * u t := hlo
    _ ≤ ∑ t, (3 * (f t * a t) + (6+Real.sqrt (12*R)) * (g t * (1 - v t))) := by
      apply sum_le_sum
      intro t _
      apply (mul_le_mul_of_nonneg_left (hu t) (hg t)).trans
      unfold a
      rw [← hf t]
      exact le_of_eq (by ring)
    _ = 3 * (∑ t, f t * a t) + (6+Real.sqrt (12*R))*((∑ t, g t)-N) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hd]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hc (by norm_num)) _

/-- If the budget is at most half the classical count, the aggregate
bound forces a gap of at least n³ / (256 √R). -/
theorem penalty (n R N G : ℝ) (hn : 1 ≤ n) (hr : n ^ 2 ≤ R) (hN : N = n ^ 3)
    (hrN : R ≤ N / 2) (hG : N ≤ G)
    (h : N - R ≤ 3 * Real.sqrt (2*n*G*(G-N)) + (6+Real.sqrt (12*R))*(G-N)) :
    n ^ 3 / (256 * Real.sqrt R) ≤ G - N := by
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hG0 : 0 < G := hN0.trans_le hG
  have hr0 : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hnr : n ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hr
  have h1r := hn.trans hnr
  have hd := sub_nonneg.mpr hG
  by_contra! hsmall
  rw [lt_div_iff₀ (by positivity), ← hN] at hsmall
  have hsr : Real.sqrt R * (G - N) < N / 256 := by linarith only [hsmall]
  have hgb : G ≤ 2*N := by
    have := mul_le_mul_of_nonneg_right h1r hd
    linarith only [hsr, this, hN0]
  have hrad : Real.sqrt (2*n*G*(G-N)) ≤ N / 8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ = 2*G*(n*(G-N)) := by ring
      _ ≤ 2*(2*N)*(N/256) := by
        have hnd := (mul_le_mul_of_nonneg_right hnr hd).trans hsr.le
        gcongr
      _ = _ := by ring
  have hs : Real.sqrt (12*R) ≤ 4 * Real.sqrt R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hr0.le]
    linarith only [hr0]
  have hlin : (6+Real.sqrt (12*R))*(G-N) ≤ 10*(N/256) := by
    calc
      _ ≤ (10 * Real.sqrt R) * (G-N) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1r, hs]) hd
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsr.le (by norm_num)
  linarith only [h, hrN, hN0, hrad, hlin]

#print axioms aggregate
#print axioms penalty
end
end GrowthSum
