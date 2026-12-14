import GrowthBasisCommon

/-! Weighted finite Hölder inequalities. The local estimate uses the
actual sum of weights on a support, which may be much smaller than a
bound using the maximum degree. -/
namespace GrowthBasis
open Finset Real
noncomputable section

variable {ι : Type} [Fintype ι]

theorem local_cube (x a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, x i ≤ 1)
    (h : ∀ i, x i ≤ a i * c i) :
    (∑ i, x i)^3 ≤ (∑ i, a i)^2 * ∑ i, c i ^ 2 := by
  have h1 := root_sum x a (fun i => x i * c i) ha (fun i => mul_nonneg (hx i) (hc i)) hx
    (fun i => by nlinarith only [mul_le_mul_of_nonneg_left (h i) (hx i)])
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h4 := sum_mul_sq_le_sq_mul_sq univ x c
  have h5 : ∑ i, x i ^ 2 ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by nlinarith only [hx i,hp i]
  have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun _ _ => sq_nonneg _))
  have h7 := h2.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))
  rcases (sum_nonneg (s:=univ) (fun i _ => hx i)).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [h7]

theorem weighted (x g k : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ i, 0 ≤ k i) (h : ∀ i, x i ^ 3 ≤ g i ^ 2 * k i ^ 2) :
    (∑ i, x i)^3 ≤ (∑ i, g i)^2 * ∑ i, k i ^ 2 := by
  have h1 := root_sum x (fun i => √(x i) * k i) g
    (fun i => mul_nonneg (sqrt_nonneg _) (hk i)) hg hx (by
    intro i
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (sqrt_nonneg _) (hk i)) (hg i))
    rw [mul_pow,mul_pow,sq_sqrt (hx i)]
    linarith only [mul_le_mul_of_nonneg_left (h i) (hx i)])
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun i => √(x i)) k
  simp only [sq_sqrt (hx _)] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  rcases (sum_nonneg (s:=univ) (fun i _ => hx i)).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [h4]

#print axioms local_cube
#print axioms weighted
end
end GrowthBasis
