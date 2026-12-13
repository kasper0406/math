import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquareBinary
open Real
noncomputable section

lemma coshSmall {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1) : cosh x ≤ exp (x^2/2) := by
  let p := 1 + x + x^2/2 + x^3/6 + 5*x^4/96
  let c := 1 + x^2/2 + x^4/8
  have hp : exp x ≤ p := by
    have h := exp_bound' hx hb (n:=4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    dsimp [p]
    linarith
  have he := one_le_exp hx
  have hq : 0 ≤ 2*c*p - (p^2+1) := by
    have hm : 0 ≤ x^4/6 + 7*x^5/48 + 7*x^6/72 + 7*x^7/288 +
        95*x^8/9216 := by positivity
    dsimp [p, c]
    linarith
  have hid : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hcp : exp (-x) ≤ p := (exp_monotone (show -x ≤ x by linarith)).trans hp
  have ha := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hcp)
  have hc : cosh x ≤ c := by
    rw [cosh_eq]
    apply le_of_mul_le_mul_left _ (show 0 < p by linarith)
    rw [← mul_div_assoc, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith
  apply hc.trans
  have hh := quadratic_le_exp_of_nonneg (show 0 ≤ x^2/2 by positivity)
  dsimp [c]
  linarith

lemma sinhSmall {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1) : sinh x ≤ cosh x * x := by
  let p := 1 + x + x^2/2 + 2*x^3/9
  have hp : exp x ≤ p := by
    have h := exp_bound' hx hb (n:=3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    dsimp [p]
    linarith
  have hq : (1-x) * p^2 ≤ 1+x := by
    have hm : 0 ≤ 5*x^3/9 + 3*x^4/4 + 17*x^5/36 + 14*x^6/81 + 4*x^7/81 :=
      by positivity
    dsimp [p]
    linarith
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos x).le hp 2)
    (sub_nonneg.mpr hb)
  have hid : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq, sinh_eq]
  apply le_of_mul_le_mul_left _ (exp_pos x)
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right
    (by norm_num : (0:ℝ) < 2)]
  linarith [congrArg (fun y : ℝ => x*y) hid]

lemma sinhNN {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinh x := by
  rw [sinh_eq]
  linarith [exp_monotone (show -x ≤ x by linarith)]

lemma coshStep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    log (cosh (a+b)) ≤ log (cosh a) + ((a+b)^2-a^2)/2 := by
  rw [log_le_iff_le_exp (cosh_pos _), exp_add, exp_log (cosh_pos _),
    show ((a+b)^2-a^2)/2 = b^2/2+a*b by ring, exp_add, cosh_add]
  have hm := mul_le_mul (sinhSmall ha ha') (sinhSmall hb hb') (sinhNN hb)
    (mul_nonneg (cosh_pos a).le ha)
  have h := mul_le_mul (coshSmall hb hb') (add_one_le_exp (a*b))
    (by positivity) (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left h (cosh_pos a).le]


lemma coshMono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    log (cosh a) ≤ log (cosh b) := by
  apply log_le_log (cosh_pos a)
  have hc : 1 ≤ cosh (b-a) := by
    rw [cosh_eq]
    linarith [add_one_le_exp (b-a), add_one_le_exp (-(b-a))]
  have hh := cosh_add a (b-a)
  rw [add_sub_cancel] at hh
  linarith [mul_nonneg (sinhNN ha) (sinhNN (sub_nonneg.mpr hab)),
    mul_le_mul_of_nonneg_left hc (cosh_pos a).le]

lemma binaryStep {L t z u : ℝ} (hL : 0 ≤ L) (hl : L ≤ 7/10)
    (ht : 1 ≤ t) (hz : 0 ≤ z) (hu : 0 ≤ u) (hb : u ≤ 1) (hc : 1+u^2 ≤ t^2+z^2) :
    L + log (cosh (L*u)) ≤ L*t + log (cosh (L*z)) := by
  rcases le_total u z with h|h
  · have hh := coshMono (mul_nonneg hL hu) (mul_le_mul_of_nonneg_left h hL)
    linarith [mul_le_mul_of_nonneg_left ht hL]
  have hm : L*(u^2-z^2) ≤ 2*(t-1) := by
    rcases le_total t (3/2) with ha|ha
    · have he : L*(t+1) ≤ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hc hL,
        mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht)]
    have hu' : u^2-z^2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu' hL]
  have h1 : L*u ≤ 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h hL
  have hh := coshStep (mul_nonneg hL hz) (sub_nonneg.mpr h2)
    (h2.trans h1) (by linarith [mul_nonneg hL hz])
  rw [add_sub_cancel] at hh
  linarith [mul_le_mul_of_nonneg_left hm hL]

/-- Every admissible binary-source triple has a comparison rectangle with
at least its diagonal sum and no greater source price. The rectangle works
simultaneously for all nonnegative output log rates s. -/
theorem binaryRectangle {t z w : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z)
    (hw : w^2 ≤ 2*(t^2+z^2)) (hb : w ≤ 2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ w ≤ √(2+2*u^2) ∧
      ∀ s : ℝ, 0 ≤ s →
      log 4 + log (cosh (log 2*u)) - s*√(2+2*u^2) ≤
      log 2 + log 2*t + log (cosh (log 2*z)) - s*w := by
  have hL : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hl : log 2 ≤ 7/10 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).2
    have h := sum_le_exp_of_nonneg (x := 7/10) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he : log 4 = log 2 + log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have hrect : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ w ≤ √(2+2*u^2) ∧
      1+u^2 ≤ t^2+z^2 := by
    by_cases hw' : w ≤ √2
    · exact ⟨0, le_rfl, zero_le_one, by simpa, by nlinarith [sq_nonneg z]⟩
    let u := √((w^2-2)/2)
    have hwp : 0 ≤ w := (sqrt_nonneg _).trans (not_le.mp hw').le
    have hh : u^2 = (w^2-2)/2 := sq_sqrt (by
      nlinarith [sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
    have hu : 0 ≤ u := sqrt_nonneg _
    refine ⟨u, hu, by nlinarith, ?_, by linarith⟩
    rw [show 2+2*u^2 = w^2 by linarith, Real.sqrt_sq hwp]
  obtain ⟨u,hu,hu',hd,hc⟩ := hrect
  refine ⟨u,hu,hu',hd,?_⟩
  intro s hs
  linarith [binaryStep hL hl ht hz hu hu' hc, mul_le_mul_of_nonneg_left hd hs]

#print axioms binaryRectangle
end
end SquareBinary
