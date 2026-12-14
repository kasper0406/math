import GrowthBasisDualCubic

/-! A dual bound for sums of three matched dictionaries. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * (y * z)) ≤ x^3 + y^3 + z^3 := by
  linarith only [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))]

theorem holder (x y z : τ → ℝ) (a b c L : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : ∑ i, x i ^ 3 ≤ L * a ^ 3)
    (h2 : ∑ i, y i ^ 3 ≤ L * b ^ 3)
    (h3 : ∑ i, z i ^ 3 ≤ L * c ^ 3) :
    ∑ i, x i * (y i * z i) ≤ L * (a*b*c) := by
  have hh (i : τ) :
      3 * (a*b*c)^2 * (x i * (y i * z i)) ≤
        (b*c)^3 * x i^3 + (a*c)^3 * y i^3 + (a*b)^3 * z i^3 := by
    have hu := amgm (b*c*x i) (a*c*y i) (a*b*z i)
      (mul_nonneg (by positivity) (hx i)) (mul_nonneg (by positivity) (hy i))
      (mul_nonneg (by positivity) (hz i))
    linarith only [hu]
  have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_add_distrib,← Finset.mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 3 * (a*b*c)^2 by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (b*c)^3 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (a*c)^3 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ (a*b)^3 by positivity)]

variable {D E H : τ → Matrix ι ι ℂ} {μ m : ℝ}

theorem triple [DecidableEq ι] (hD : Frame D μ m) (hE : Frame E μ m) (hH : Frame H μ m) (A B C : M) :
    ‖((∑ t, term (D t) (E t) (H t))ᴴ * term A B C).trace‖ ≤
      (1+μ*m^2) * growth A B C := by
  classical
  by_cases hg : growth A B C = 0
  · have he := norm_eq_zero.mp ((GrowthCut.term_norm A B C).trans hg)
    simp [he,hg]
  have ha : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (fun hh => hg (by simp [growth,← hh]))
  have hb : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (fun hh => hg (by simp [growth,← hh]))
  have hc : 0 < ‖C‖ := lt_of_le_of_ne (norm_nonneg _) (fun hh => hg (by simp [growth,← hh]))
  rw [conjTranspose_sum,Finset.sum_mul,trace_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [pairing,norm_mul]
  exact holder _ _ _ _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) ha hb hc (cubic hD A) (cubic hE B) (cubic hH C)

#print axioms amgm
#print axioms holder
#print axioms triple
end
end GrowthBasis.Dual
