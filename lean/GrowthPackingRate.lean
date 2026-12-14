import GrowthPackingPooledCost

/-! A concrete exponential rate for the 2w-1 node grid. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

theorem modest (hd : d ≤ w) (hh : 80 * (h-1) ≤ w) :
    overhead (w+d) h ^ 4 ≤ (2:ℝ)^w := by
  have he : Real.exp 2 ≤ 8 := by
    rw [show (2:ℝ) = (↑(32:ℕ):ℝ) * (1/16) by norm_num,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) _).trans ?_
    norm_num
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [← pow_mul,overhead,mul_pow,← Real.exp_nat_mul]
  have h1 : ((32:ℝ)^(h-1))^(4*4) ≤ 2^w := by
    rw [show (32:ℝ) = 2^5 by norm_num,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : Real.exp (↑(4*4:ℕ) * (((w+d:ℕ):ℝ)/16)) ≤ 8^w := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he w)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith [show (d:ℝ) ≤ w by exact_mod_cast hd]
  refine (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_pow,← pow_mul,Nat.mul_comm w,pow_mul]
  norm_num

variable {G τ : Type*} [Fintype G] [Fintype τ]
variable (a : G → τ → ℕ → 𝕜) (b : G → τ → ℕ → Fin w → 𝕜) (c : G → τ → ℕ → 𝕜)

theorem rate {u : G → ℕ → 𝕜} (hu : Groups w d h u) (R : ℕ → ℕ → 𝕜[X])
    (hf : ∀ g, ∀ i ∈ targets w, ∑ t, a g t i * slope (b g t i) * c g t i =
      ∑ k ∈ grid w d, u g k * (cleared w d i k (R i k)).coeff 1)
    (hw : w = d+2) (hd : 0 < d) (hh : 80 * (h-1) ≤ w) :
    (2:ℝ)^w ≤ (8 * d * ((w+d:ℕ):ℝ) * Real.sqrt ((w:ℝ)^3) * pooledPrice a b c)^2 := by
  let z := 8 * (d:ℝ) * ((w+d:ℕ):ℝ) * Real.sqrt ((w:ℝ)^3) * pooledPrice a b c
  have he : (2:ℝ)^w ≤ z * overhead (w+d) h ^ 2 := by
    have h2 : (2:ℝ) ≤ 2^d := le_self_pow₀ (by norm_num) (by omega)
    have h1 : (2:ℝ)^w ≤ 8 * (2^d - 1) := by
      rw [hw,pow_add]
      linarith
    refine (h1.trans (mul_le_mul_of_nonneg_left (pooled_cost a b c hu R hf)
      (by norm_num))).trans_eq ?_
    unfold z
    ring
  have h1 := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,← pow_mul (overhead (w+d) h) 2 2,show 2*2=4 by decide] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (modest (by omega) hh) (sq_nonneg z))
  rw [pow_two ((2:ℝ)^w)] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

#print axioms modest
#print axioms rate
end
end GrowthPacking
