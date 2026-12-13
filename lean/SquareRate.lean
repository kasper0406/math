import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spectral comparison on the square, conditional only on the scalar metric constraints. -/
namespace SquareRate
open Real
noncomputable section

/-- A calculus-free estimate using the degree-five Taylor polynomial for exp. -/
lemma coshQuartic {x : ℝ} (hx : 0 ≤ x) :
    1 + x^2/2 + x^4/36 ≤ cosh x := by
  let p := 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120
  let c := 1 + x^2/2 + x^4/36
  have hp : p ≤ exp x := by
    have h := sum_le_exp_of_nonneg hx 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    dsimp [p]
    linarith
  have hcp : c ≤ p := by
    dsimp [p, c]
    linarith [show 0 ≤ x^3 by positivity, show 0 ≤ x^4 by positivity,
      show 0 ≤ x^5 by positivity]
  have hq : 0 ≤ p^2 + 1 - 2*c*p := by
    have hm : 0 ≤ x^4/36 + x^5/36 + x^6/60 + x^7/216 +
        19*x^8/8640 + x^9/4320 + x^10/14400 := by positivity
    dsimp [p, c]
    linarith
  have he : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq]
  change c ≤ _
  apply le_of_mul_le_mul_left _ (exp_pos x)
  have hh := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ exp x + p - 2*c by linarith)
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

lemma logThree : 1 < log 3 := by
  apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).2
  have h := exp_bound' (x := 1) (by norm_num) le_rfl (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma logTwo : log 2 < 7/10 := by
  apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).2
  have h := sum_le_exp_of_nonneg (x := 7/10) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma expSmall {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    exp y ≤ 1 + y + y^2/2 + 2*y^3/9 := by
  have h := exp_bound' hy hy' (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The radial logarithm bound in Section 3, with s ≥ 1 and
s²+x² = (s+y)². -/
lemma radial {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (s+y)^2 ≤ s^2+x^2) : y ≤ log (cosh x) := by
  have hc : 0 < cosh x := by rw [cosh_eq]; positivity
  apply (le_log_iff_exp_le hc).2
  have hu : y^2 + 2*y ≤ x^2 := by nlinarith
  by_cases hb : y ≤ 1
  · have hm : 8*y^3 ≤ x^4 := by
      nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (y-2)),
        mul_self_le_mul_self (show 0 ≤ y^2 + 2*y by positivity) hu]
    linarith [expSmall hy hb, coshQuartic hx]
  · have ha : log 2 + y < x := by
      have hh : y + 7/10 < x := by nlinarith
      linarith [logTwo]
    have hb' := exp_lt_exp.mpr ha
    rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2)] at hb'
    rw [cosh_eq]
    linarith [exp_pos (-x)]


/-- Log prices written with exponentials to avoid real-power conventions. -/
def src (t z : ℝ) : ℝ := log (exp (log 3 * (t+z)) + exp (log 3 * (t-z)))
def tgt (w : ℝ) : ℝ := log (1 + 2 * exp (log 2 * w))
def radius (t z : ℝ) : ℝ := √(t^2+z^2)

lemma expSum (L t z : ℝ) :
    log (exp (L * (t+z)) + exp (L * (t-z))) = log 2 + L*t + log (cosh (L*z)) := by
  have hc : 0 < cosh (L*z) := by rw [cosh_eq]; positivity
  apply exp_injective
  rw [exp_log (by positivity), exp_add, exp_add,
    exp_log (by norm_num : (0:ℝ) < 2), exp_log hc, cosh_eq,
    mul_add, mul_sub, sub_eq_add_neg, exp_add, exp_add]
  ring

lemma src_one : src 1 0 = log 6 := by
  unfold src
  norm_num [exp_log]

lemma target_pos (w : ℝ) : 0 < tgt w := by
  apply log_pos
  linarith [exp_pos (log 2 * w)]

lemma benchmark : log 6 < tgt (√2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : 5/2 < exp (log 2 * √2) := by
    apply lt_of_not_ge
    intro h
    have hu := pow_le_pow_left₀ (exp_pos _).le h 5
    rw [← exp_nat_mul] at hu
    have hm : (7:ℕ) * log 2 < (5:ℕ) * (log 2 * √2) := by
      have hh : (7:ℝ)/5 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
      push_cast
      nlinarith
    have hz := exp_lt_exp.mpr hm
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at hz
    have hc := hz.trans_le hu
    norm_num at hc
  apply log_lt_log (by norm_num)
  linarith

lemma logSlope : log 2 * √2 < log 3 := by
  have ha : √2 < 3/2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hb : (3:ℕ) * log 2 < (2:ℕ) * log 3 := by
    rw [← exp_lt_exp, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2),
      exp_log (by norm_num : (0:ℝ) < 3)]
    norm_num
  push_cast at hb
  nlinarith

lemma radius_sq (t z : ℝ) : radius t z ^ 2 = t^2 + z^2 :=
  Real.sq_sqrt (by positivity)

lemma radius_le {t z : ℝ} (ht : 1 ≤ t) : t ≤ radius t z := by
  have hp : 0 ≤ radius t z := sqrt_nonneg _
  nlinarith [radius_sq t z, sq_nonneg z]

lemma sourceRadial {L t z : ℝ} (hL : 1 ≤ L) (ht : 1 ≤ t) (hz : 0 ≤ z) :
    log 2 + L * radius t z ≤ log (exp (L*(t+z)) + exp (L*(t-z))) := by
  have hp : 0 < L := by linarith
  have hr := radius_le (z:=z) ht
  have h := radial (s:=L*t) (x:=L*z) (y:=L*(radius t z-t))
    (by nlinarith) (by positivity) (mul_nonneg hp.le (sub_nonneg.mpr hr))
    (by linarith [congrArg (fun x : ℝ => L^2 * x) (radius_sq t z)])
  rw [expSum]
  linarith

lemma source_lower {t z : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z) :
    log 6 + log 3 * (radius t z - 1) ≤ src t z := by
  unfold src
  have h := sourceRadial logThree.le ht hz
  have h0 := src_one
  rw [src, expSum, mul_zero, cosh_zero, log_one] at h0
  linarith

lemma tgt_mono : StrictMono tgt := by
  intro x y h
  apply log_lt_log (by positivity)
  have he := exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (log_pos (by norm_num : (1:ℝ) < 2)))
  linarith

lemma diagBound {t z w : ℝ} (hw : w^2 ≤ 2*(t^2+z^2)) :
    w ≤ √2 * radius t z := by
  have hu : (√2 * radius t z)^2 = 2*(t^2+z^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), radius_sq]
  have hn : 0 ≤ √2 * radius t z := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  nlinarith

lemma target_upper {t z w : ℝ} (ht : 1 ≤ t) (hw : w^2 ≤ 2*(t^2+z^2)) :
    tgt w ≤ tgt (√2) + (log 2 * √2)*(radius t z - 1) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hr : 1 ≤ radius t z := ht.trans (radius_le ht)
  have hw' := diagBound hw
  apply (tgt_mono.monotone hw').trans
  apply exp_le_exp.mp
  rw [exp_add, tgt, tgt, exp_log (by positivity), exp_log (by positivity), add_mul,
    mul_assoc (2:ℝ), ← exp_add]
  rw [show log 2 * √2 + log 2 * √2 * (radius t z - 1) =
    log 2 * (√2 * radius t z) by ring]
  linarith [one_le_exp (show 0 ≤ log 2 * √2 * (radius t z - 1) from
    mul_nonneg (by positivity) (sub_nonneg.mpr hr))]

lemma radius_one {t z : ℝ} (ht : 1 ≤ t) (hr : radius t z = 1) : t = 1 ∧ z = 0 := by
  have hh : t = 1 := le_antisymm ((radius_le (z:=z) ht).trans_eq hr) ht
  have h := radius_sq t z
  rw [hr, hh] at h
  exact ⟨hh, sq_eq_zero_iff.mp (by linarith)⟩

/-- At every other triple of matching data the log difference is strictly worse. -/
theorem strictPeak {t z w : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z)
    (hw : w^2 ≤ 2*(t^2+z^2)) (hne : ¬ (t=1 ∧ z=0 ∧ w=√2)) :
    tgt w - src t z < tgt (√2) - log 6 := by
  rcases (ht.trans (radius_le (z:=z) ht)).eq_or_lt with he|hl
  · obtain ⟨rfl,rfl⟩ := radius_one ht he.symm
    have hs : w ≤ √2 := by
      nlinarith [sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hw' : w < √2 := hs.lt_of_ne (fun h => hne ⟨rfl,rfl,h⟩)
    rw [src_one]
    linarith [tgt_mono hw']
  · linarith [target_upper ht hw, source_lower ht hz, mul_lt_mul_of_pos_right logSlope
      (sub_pos.mpr hl)]

theorem rateCompare {t z w : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z)
    (hw : w^2 ≤ 2*(t^2+z^2)) :
    log 6 / tgt (√2) ≤ src t z / tgt w ∧
    (log 6 / tgt (√2) = src t z / tgt w ↔ t=1 ∧ z=0 ∧ w=√2) := by
  by_cases h : t=1 ∧ z=0 ∧ w=√2
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [src_one]
  have hs : log 6 ≤ src t z :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith [logThree])
      (sub_nonneg.mpr (ht.trans (radius_le ht))))) (source_lower ht hz)
  have he : log 6 / tgt (√2) < src t z / tgt w := by
    rw [div_lt_div_iff₀ (target_pos _) (target_pos _)]
    have hu := mul_lt_mul_of_pos_left (strictPeak ht hz hw h)
      (log_pos (by norm_num : (1:ℝ) < 6))
    have hv := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr benchmark.le)
    linarith
  exact ⟨he.le, iff_of_false he.ne h⟩


/-- The nonbinary branch of the common-label tradeoff in Theorem 4.
Here s is the per-diagonal log rate and q may even be real. -/
theorem extraction {q s t z w : ℝ} (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hs' : s ≤ log q / √2) (ht : 1 ≤ t) (hz : 0 ≤ z) (hw : w^2 ≤ 2*(t^2+z^2)) :
    log (2*q) - √2*s ≤ log (exp (log q*(t+z)) + exp (log q*(t-z))) - s*w := by
  have hL : 1 ≤ log q :=
    logThree.le.trans (log_le_log (by norm_num) hq)
  have h := sourceRadial hL ht hz
  have hr := ht.trans (radius_le (z:=z) ht)
  have hp := mul_le_mul_of_nonneg_left (diagBound hw) hs
  have hc := mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < √(2:ℝ))).mp hs'))
    (sub_nonneg.mpr hr)
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : q ≠ 0)]
  linarith

lemma targetGrowth {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    tgt a + (log 2/2)*(b-a) ≤ tgt b := by
  let c := (log 2/2)*(b-a)
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hce : 1 ≤ exp c := one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have hae : 1 ≤ exp (log 2 * a) := one_le_exp (by positivity)
  have h := mul_nonneg (sub_nonneg.mpr hce)
    (show 0 ≤ 2 * exp (log 2 * a) * exp c - 1 by nlinarith)
  change tgt a + c ≤ tgt b
  rw [← exp_le_exp, exp_add, tgt, tgt, exp_log (by positivity), exp_log (by positivity)]
  rw [show log 2 * b = log 2 * a + c + c by dsimp [c]; ring, exp_add, exp_add]
  linarith

/-- Quantitative penalty for leaving the square in the selector of Corollary 3. -/
theorem stability {t z w : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z) (hw0 : 0 ≤ w)
    (hw : w^2 ≤ 2*(t^2+z^2)) :
    (log 3 - log 2 * √2)*(radius t z - 1) +
    (log 2 / 2)*(√2 * radius t z - w) ≤
    (tgt (√2) - log 6) - (tgt w - src t z) := by
  have hu : (√2 * radius t z)^2 ≤ 2*(t^2+z^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), radius_sq]
  linarith [targetGrowth hw0 (diagBound hw), target_upper ht hu, source_lower ht hz]


/-- Convert the two opposite-side sums u and v to radius coordinates. -/
lemma matchingCoordinates {u v w : ℝ} (hper : 2 ≤ u+v) (hdiag : w^2 ≤ u^2+v^2) :
    1 ≤ (u+v)/2 ∧ 0 ≤ |u-v|/2 ∧
    w^2 ≤ 2*(((u+v)/2)^2+(|u-v|/2)^2) ∧
    src ((u+v)/2) (|u-v|/2) = log (exp (log 3*u) + exp (log 3*v)) ∧
    (((u+v)/2 = 1 ∧ |u-v|/2 = 0 ∧ w=√2) ↔ (u=1 ∧ v=1 ∧ w=√2)) := by
  refine ⟨by linarith, by positivity, ?_, ?_, ?_⟩
  · rw [div_pow |u-v|, sq_abs]
    linarith
  · unfold src
    rcases le_total v u with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      congr 1
      ring_nf
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      congr 1
      ring_nf
  · constructor
    · rintro ⟨ha,hb,hc⟩
      have hh := abs_eq_zero.mp (show |u-v|=0 by linarith)
      exact ⟨by linarith,by linarith,hc⟩
    · rintro ⟨rfl,rfl,rfl⟩
      norm_num

/-- Full lower bound, equality characterization and peak supplied by the
two scalar metric inequalities on the matching sums u, v and w. -/
theorem matchingRates {u v w : ℝ} (hper : 2 ≤ u+v) (hdiag : w^2 ≤ u^2+v^2) :
    let X := log (exp (log 3*u) + exp (log 3*v))
    let Y := tgt w
    let best := u=1 ∧ v=1 ∧ w=√2
    log 6 / tgt (√2) ≤ X / Y ∧
    (log 6 / tgt (√2) = X / Y ↔ best) ∧
    Y - X ≤ tgt (√2) - log 6 ∧
    (Y - X = tgt (√2) - log 6 ↔ best) := by
  obtain ⟨ht,hz,hw,hsrc,heq⟩ := matchingCoordinates hper hdiag
  obtain ⟨hle,he⟩ := rateCompare ht hz hw
  rw [hsrc] at hle he
  refine ⟨hle,he.trans heq,?_⟩
  by_cases hh : u=1 ∧ v=1 ∧ w=√2
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    norm_num [exp_log]
  · have hs := strictPeak ht hz hw (mt heq.mp hh)
    rw [hsrc] at hs
    exact ⟨hs.le,iff_of_false hs.ne hh⟩

#print axioms rateCompare
#print axioms strictPeak
#print axioms stability
#print axioms extraction
#print axioms matchingRates
end
end SquareRate
