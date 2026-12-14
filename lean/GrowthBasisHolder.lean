import GrowthConditionalLaw

/-! Two finite Hölder bounds for the conditional label caps. -/
namespace GrowthBasis
open Finset Real
noncomputable section

variable {ι : Type} [Fintype ι]

theorem root_sum (x a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ^ 2 ≤ a i * b i) :
    (∑ i, x i)^2 ≤ (∑ i, a i) * (∑ i, b i) := by
  have he (i) : x i ≤ √(a i) * √(b i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (ha i),sq_sqrt (hb i)]
    exact h i
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => √(a i)) (fun i => √(b i))
  simp only [sq_sqrt (ha _),sq_sqrt (hb _)] at hh
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => hx i) (sum_le_sum fun i _ => he i) 2).trans hh

theorem cube (x a b c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, x i ≤ 1)
    (h : ∀ i, x i ≤ a i * b i * c i) :
    (∑ i, x i)^3 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) * ∑ i, c i ^ 2 := by
  have h1 := root_sum x (fun i => a i * b i) (fun i => x i * c i)
    (fun i => mul_nonneg (ha i) (hb i)) (fun i => mul_nonneg (hx i) (hc i)) hx
    (fun i => by nlinarith only [mul_le_mul_of_nonneg_left (h i) (hx i)])
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := sum_mul_sq_le_sq_mul_sq univ a b
  have h4 := sum_mul_sq_le_sq_mul_sq univ x c
  have h5 : ∑ i, x i ^ 2 ≤ ∑ i, x i :=
    sum_le_sum fun i _ => by nlinarith only [hx i,hp i]
  have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun _ _ => sq_nonneg _))
  have h7 := h2.trans (mul_le_mul h3 h6 (sq_nonneg _) (by positivity))
  rcases (sum_nonneg (s:=univ) (fun i _ => hx i)).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [h7]

theorem aggregate (x g : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, x i ^ 3 ≤ g i ^ 2) :
    (∑ i, x i)^3 ≤ (∑ i, g i)^2 * Fintype.card ι := by
  have h1 := root_sum x (fun i => √(x i)) g (fun i => sqrt_nonneg _) hg hx (by
    intro i
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (hg i))
    rw [mul_pow,sq_sqrt (hx i)]
    linarith only [mul_le_mul_of_nonneg_left (h i) (hx i)])
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun i => √(x i)) (fun _ => (1:ℝ))
  simp only [mul_one,sq_sqrt (hx _),one_pow,sum_const,card_univ,nsmul_eq_mul] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  rcases (sum_nonneg (s:=univ) (fun i _ => hx i)).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [h4]

#print axioms cube
#print axioms aggregate
end
end GrowthBasis
