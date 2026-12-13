import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic steps of the four-site spectral comparison. -/
namespace Square

/-- Add twice Ptolemy's inequality to the quadrilateral inequality. -/
theorem matchingBound (a b c d e f : ℝ)
    (quad : e^2 + f^2 ≤ a^2 + b^2 + c^2 + d^2)
    (ptol : e*f ≤ a*c + b*d) :
    (e+f)^2 ≤ (a+c)^2 + (b+d)^2 := by
  nlinarith

/-- In a CAT(0) space the four adjacent sums of squares each dominate
the half sum of squared diagonals when the diagonals share a midpoint. -/
theorem squareRigidity (a b c d e f : ℝ)
    (s : a+c = 1) (t : b+d = 1)
    (diag : (e+f)^2 = 2)
    (quad : e^2 + f^2 = a^2 + b^2 + c^2 + d^2)
    (h₁ : e^2 + f^2 ≤ 2*(a^2 + b^2))
    (h₂ : e^2 + f^2 ≤ 2*(b^2 + c^2))
    (h₃ : e^2 + f^2 ≤ 2*(c^2 + d^2))
    (h₄ : e^2 + f^2 ≤ 2*(d^2 + a^2)) :
    a = 1/2 ∧ b = 1/2 ∧ c = 1/2 ∧ d = 1/2 ∧ e = f := by
  have ac : a^2 = c^2 := by linarith
  have bd : b^2 = d^2 := by linarith
  have ha : a = 1/2 := by nlinarith [congrArg (fun x : ℝ => x * (a-c)) s]
  have hb : b = 1/2 := by nlinarith [congrArg (fun x : ℝ => x * (b-d)) t]
  have hc : c = 1/2 := by linarith
  have hd : d = 1/2 := by linarith
  rw [ha,hb,hc,hd] at quad
  have h : (e-f)^2 = 0 := by nlinarith
  exact ⟨ha,hb,hc,hd,sub_eq_zero.mp (sq_eq_zero_iff.mp h)⟩

/-- A polynomial certificate for a strict tree comparison. -/
theorem treePolynomial (x : ℝ) (hx : 1 ≤ x) :
    x^3 + 4*x^5 < 3*x^6 + 3 := by
  let y := x-1
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have h : 0 ≤ 3*y^6 + 14*y^5 + 25*y^4 +
      19*(y-1/4)^2*(y+1/2) + 2*(y-23/64)^2 := by positivity
  dsimp [y] at h
  linarith

/-- Transfer a strict comparison at the square using linear bounds away
from its radius. U and V are the two log values at that radius. -/
theorem ratioBound (U V X Y h : ℝ) (hu : 0 < U) (huv : U < V)
    (hh : 0 ≤ h) (hx : U+h ≤ X) (hy : Y ≤ V+h) :
    Y * U ≤ X * V := by
  nlinarith [mul_nonneg hh (sub_nonneg.mpr huv.le),
    mul_le_mul_of_nonneg_right hx (le_trans hu.le huv.le),
    mul_le_mul_of_nonneg_right hy hu.le]

#print axioms matchingBound
#print axioms squareRigidity
#print axioms treePolynomial
#print axioms ratioBound
end Square
