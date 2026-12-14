import GrowthPackingAdaptive

/-! A lower bound in terms of the norm of the target functionals. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}
variable {G τ : Type*} [Fintype G] [Fintype τ]

theorem adaptive_bound {u : G → ℕ → ℕ → 𝕜} (hu : Adaptive w d h u)
    {z : G → ℕ → ℝ} (hz : ∀ i ∈ targets w, ∀ g, Limited w d h i (u g i) (z g i))
    {Z : ℝ} (hb : ∀ i ∈ targets w, ∑ g, z g i ≤ Z) (hw : 0 < w) :
    (2:ℝ)^d - 1 ≤ (d:ℝ) * (((w+d:ℕ):ℝ) * (overhead (w+d) h ^ 2 * Z)) := by
  have hh (r : ℕ) (hr : r ∈ range d) :
      (d.choose (r+1):ℝ) ≤ ((w+d:ℕ):ℝ) * (overhead (w+d) h ^ 2 * Z) := by
    obtain ⟨i,hi,he⟩ := adaptive_node hu hz hw (Nat.succ_pos r) (mem_range.mp hr)
    exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb i hi)
      (sq_nonneg _)) (Nat.cast_nonneg _))
  have ha := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul] at ha
  have he := Nat.sum_range_choose d
  rw [sum_range_succ',Nat.choose_zero_right] at he
  refine le_trans (le_of_eq ?_) ha
  exact (sub_eq_iff_eq_add.mpr (by exact_mod_cast he.symm))

theorem adaptive_rate {u : G → ℕ → ℕ → 𝕜} (hu : Adaptive w d h u)
    {price : G → ℕ → ℝ}
    (hz : ∀ i ∈ targets w, ∀ g, Limited w d h i (u g i) (price g i))
    {Z : ℝ} (hb : ∀ i ∈ targets w, ∑ g, price g i ≤ Z)
    (hw : w = d+2) (hd : 0 < d) (hh : 80 * (h-1) ≤ w) :
    (2:ℝ)^w ≤ (8 * d * ((w+d:ℕ):ℝ) * Z)^2 := by
  let z := 8 * (d:ℝ) * ((w+d:ℕ):ℝ) * Z
  have he : (2:ℝ)^w ≤ z * overhead (w+d) h ^ 2 := by
    have h2 : (2:ℝ) ≤ 2^d := le_self_pow₀ (by norm_num) (by omega)
    have h1 : (2:ℝ)^w ≤ 8 * (2^d - 1) := by
      rw [hw,pow_add]
      linarith
    refine (h1.trans (mul_le_mul_of_nonneg_left (adaptive_bound hu hz hb (by omega))
      (by norm_num))).trans_eq ?_
    unfold z
    ring
  have h1 := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,← pow_mul (overhead (w+d) h) 2 2,show 2*2=4 by decide] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (modest (by omega) hh) (sq_nonneg z))
  rw [pow_two ((2:ℝ)^w)] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

#print axioms adaptive_bound
#print axioms adaptive_rate
end
end GrowthPacking
