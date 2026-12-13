import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar last step of the additive growth bound. The rank lower bound
and the analytic estimate for the overlap are hypotheses. No matrix or
partial transpose argument is encoded in this file. -/
namespace GrowthGap
open Real
noncomputable section

/-- Absorb this constant on the left when stating the growth penalty. -/
def K (C : ℝ) : ℝ := (16 * (C^2 + C))^5 + (16*C)^2

variable {n R D H C : ℝ}

private theorem firstCase (hn : 0 < n) (hr : 0 < R) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hsize : R^3 ≤ n^8) (h : n^6 ≤ 16 * R * (C^2 + C) * (n * D)) :
    n^17 ≤ K C * R^2 * D^5 := by
  have ha : n^5 ≤ 16 * (C^2 + C) * R * D := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h]
  have hb := pow_le_pow_left₀ (by positivity) ha 5
  apply le_of_mul_le_mul_left _ (show 0 < n^8 by positivity)
  calc
    n^8 * n^17 = (n^5)^5 := by ring
    _ ≤ (16 * (C^2 + C) * R * D)^5 := hb
    _ = R^3 * ((16 * (C^2 + C))^5 * R^2 * D^5) := by ring
    _ ≤ n^8 * ((16 * (C^2 + C))^5 * R^2 * D^5) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ ≤ n^8 * (K C * R^2 * D^5) := by
      unfold K
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
          (sq_nonneg _)) (by positivity)) (by positivity)

private theorem secondCase (hn : 0 < n) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (h : n^6 ≤ 16 * R * C * (√(D^5) / √(n^5))) :
    n^17 ≤ K C * R^2 * D^5 := by
  have hs : n^6 * √(n^5) ≤ 16 * R * C * √(D^5) := by
    rw [← le_div_iff₀ (by positivity), mul_div_assoc]
    exact h
  calc
    n^17 = (n^6 * √(n^5))^2 := by rw [mul_pow, sq_sqrt (by positivity)]; ring
    _ ≤ (16 * R * C * √(D^5))^2 := pow_le_pow_left₀ (by positivity) hs 2
    _ = (16*C)^2 * R^2 * D^5 := by rw [mul_pow, sq_sqrt (by positivity)]; ring
    _ ≤ K C * R^2 * D^5 := by
      unfold K
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) (by positivity)

/-- Use the rank estimate for H to absorb the H sqrt(N) term, then
the square of H/2 - C sqrt(nD) to absorb the mixed term. -/
theorem penalty (hn : 0 < n) (hr : 0 < R) (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (hsmall : 64 * R ≤ n^3) (hsize : R^3 ≤ n^8)
    (hrank : n^3 ≤ 2 * √R * H)
    (hoverlap : H^2 ≤ H * (√(n^3) + C * √(n*D)) + C * (n*D + √(D^5) / √(n^5))) :
    n^17 ≤ K C * R^2 * D^5 := by
  have he : n^6 ≤ 4 * R * H^2 := by
    have hu := pow_le_pow_left₀ (by positivity) hrank 2
    rw [mul_pow, mul_pow, sq_sqrt hr.le] at hu
    linarith only [hu]
  have hf : 16 * n^3 ≤ H^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
    linarith only [he, mul_le_mul_of_nonneg_right hsmall (sq_nonneg H)]
  have hg : 4 * √(n^3) ≤ H := by
    apply le_of_sq_le_sq _ hh
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [hf]
  have hx : H^2 ≤ 2 * ((C^2+C) * (n*D) + C * (√(D^5) / √(n^5))) := by
    have hu : (C * √(n*D))^2 = C^2 * (n*D) := by rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [hoverlap, mul_le_mul_of_nonneg_left hg hh,
      sq_nonneg (H/2 - C * √(n*D)), hu]
  rcases le_total ((C^2+C) * (n*D)) (C * (√(D^5) / √(n^5))) with h | h
  · apply secondCase hn hd hc
    linarith only [he, mul_le_mul_of_nonneg_left hx hr.le, mul_le_mul_of_nonneg_left h hr.le]
  · apply firstCase hn hr hd hc hsize
    linarith only [he, mul_le_mul_of_nonneg_left hx hr.le, mul_le_mul_of_nonneg_left h hr.le]

/-- At the exact product budget R ≤ n^(9/4), the conclusion reads
D ≥ n^(5/2) / K(C)^(1/5) when C is positive. -/
theorem nineFourths (hn : 0 < n) (hr : 0 < R) (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (hsmall : 64 * R ≤ n^3) (hbudget : R^4 ≤ n^9)
    (hrank : n^3 ≤ 2 * √R * H)
    (hoverlap : H^2 ≤ H * (√(n^3) + C * √(n*D)) + C * (n*D + √(D^5) / √(n^5))) :
    n^25 ≤ (K C)^2 * D^10 := by
  have hsize : R^3 ≤ n^8 := by
    by_cases h : 1 ≤ n
    · by_cases h' : n ≤ R
      · apply le_of_mul_le_mul_left _ hr
        linarith only [hbudget, mul_le_mul_of_nonneg_right h' (show 0 ≤ n^8 by positivity)]
      · exact le_trans (pow_le_pow_left₀ hr.le (le_of_not_ge h') 3)
          (pow_le_pow_right₀ h (by decide))
    · have h' : R ≤ n^3 := by linarith
      have hu := pow_le_pow_left₀ hr.le h' 3
      linarith only [hu, mul_le_mul_of_nonneg_right (le_of_not_ge h)
        (show 0 ≤ n^8 by positivity)]
  have hs := penalty hn hr hd hh hc hsmall hsize hrank hoverlap
  have ht := pow_le_pow_left₀ (show 0 ≤ n^17 by positivity) hs 2
  apply le_of_mul_le_mul_left _ (show 0 < n^9 by positivity)
  linarith only [ht, mul_le_mul_of_nonneg_right hbudget
    (show 0 ≤ (K C)^2 * D^10 by positivity)]

#print axioms penalty
#print axioms nineFourths
end
end GrowthGap
