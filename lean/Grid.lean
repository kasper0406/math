import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No three near-integers can have a second difference in [1/8,1/2].
The grid is the spacing in the binade of the unscaled product. -/
namespace Grid

theorem separation (x y z : ℝ) (i j k : ℤ)
    (lo : 1/8 ≤ x - 2*y + z) (hi : x - 2*y + z ≤ 1/2) :
    1/8 ≤ |x-i| + 2*|y-j| + |z-k| := by
  rcases le_or_gt (i - 2*j + k) 0 with h | h
  · have hh : (i : ℝ) - 2*j + k ≤ 0 := by exact_mod_cast h
    linarith only [lo, hh, le_abs_self (x-i), neg_le_abs (y-j), le_abs_self (z-k)]
  · have h1 : (1 : ℤ) ≤ i - 2*j + k := h
    have hh : (1 : ℝ) ≤ i - 2*j + k := by exact_mod_cast h1
    linarith only [hi, hh, neg_le_abs (x-i), le_abs_self (y-j), neg_le_abs (z-k)]

/-- w is the exact scaled mantissa and i is a closest endpoint in grid units.
v is squared relative error in expectation divided by the unit spacing squared. -/
theorem one (x w v : ℝ) (i j : ℤ)
    (size : w^2 ≤ 16) (far : 1/2 ≤ |x-j|)
    (formula : v * w^2 = |x-i| * |x-j|) (pos : 0 ≤ v) :
    |x-i| ≤ 32*v := by
  linarith only [mul_le_mul_of_nonneg_left far (abs_nonneg (x-i)), formula,
    mul_le_mul_of_nonneg_left size pos]

theorem variance (a u h x y z v₀ v₁ v₂ : ℝ) (i j k : ℤ)
    (hx : x = a/h) (hy : y = a*(1+u)/h) (hz : z = a*(1+u)^2/h)
    (lo : 1/8 ≤ a*u^2/h) (hi : a*u^2/h ≤ 1/2)
    (e₀ : |x-i| ≤ 32*v₀) (e₁ : |y-j| ≤ 32*v₁) (e₂ : |z-k| ≤ 32*v₂) :
    1/1024 ≤ (v₀ + 2*v₁ + v₂)/4 := by
  have he : x - 2*y + z = a*u^2/h := by rw [hx,hy,hz]; ring
  rw [← he] at lo hi
  linarith only [separation x y z i j k lo hi, e₀, e₁, e₂]

#print axioms one
#print axioms variance
end Grid
