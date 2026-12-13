import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Scalar inequalities for the deadline-dependent recall bounds.
    This file does not formalize the matrix or scheduling arguments. -/
namespace DeadlineRecall

theorem scalar_identity (x v : ℝ) :
    ((1-x)^2-1)*(v+x^2) + x^2*(1+v) =
      x*(1-x)*(x*(1-x)-2*v) := by ring

theorem scalar_threshold (x v : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (hv : 1/8 ≤ v) :
    (1-x)^2 + x^2*(1+v)/(v+x^2) ≤ 1 := by
  have hp : 0 < v+x^2 := by nlinarith [sq_nonneg x]
  have ha : x*(1-x)-2*v ≤ 0 := by nlinarith [sq_nonneg (2*x-1)]
  have hb := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (sub_nonneg.mpr h1)) ha
  rw [← scalar_identity] at hb
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  linarith

theorem below_threshold (v : ℝ) (hv : 0 < v) (hs : v < 1/8) :
    1 < 1/4 + (1+v)/(1+4*v) := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith : 0 < 1+4*v)]
  linarith

theorem eigenline_gap (p v s : ℝ) (hv : 0 < v) (hp : 0 ≤ p)
    (hs : s^2 = v*(1+v)) :
    p*(1-p)/(p+v) ≤ 1+2*v-2*s := by
  rw [div_le_iff₀ (by linarith : 0 < p+v)]
  nlinarith [sq_nonneg (p+v-s)]

theorem eigenline_sharp (v s : ℝ) (h : 0 < s) (hs : s^2 = v*(1+v)) :
    (s-v)*(1-(s-v))/(s-v+v) = 1+2*v-2*s := by
  rw [div_eq_iff (by linarith : s-v+v ≠ 0)]
  nlinarith

end DeadlineRecall

namespace DeadlineRecall

def h (x : ℝ) : ℝ := 2*x*(1-x)

theorem low_step (x b : ℝ) :
    (1-b)^2*h x + h b - h (x+b) = 4*b*x^2+b^2*h x := by
  unfold h
  ring

theorem high_step (x b : ℝ) :
    (1-b)^2*h x + h b - h ((1-b)*x) = 2*b*(1-b)*(1-x) := by
  unfold h
  ring

#print axioms scalar_threshold
#print axioms below_threshold
#print axioms eigenline_gap
#print axioms eigenline_sharp
#print axioms low_step
#print axioms high_step
end DeadlineRecall
