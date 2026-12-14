import GrowthGridLocal

/-! Compare both orientations. The endpoint weights may differ by
arbitrary factors, even with arbitrarily close nodes. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable {E T : Finset K} {ε : ℝ}

theorem absorb {x y t s : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (ht : 1 ≤ t) (hl : s*t ≤ 1) (hu : s ≤ 1)
    (h1 : t*x ≤ 2*(a*y) + s*(2*(a*x)+2*(a*y)))
    (h2 : y ≤ 2*(a*x) + s*(2*(a*y)+2*(a*x))) :
    t ≤ 64*a^2 := by
  by_cases he : 4*s*a ≤ 1
  · have h3 : t*x ≤ 8*a*y := by
      linarith only [h1,mul_le_mul_of_nonneg_right he hx.le,
        mul_le_mul_of_nonneg_right hu (mul_nonneg ha hy.le),
        mul_le_mul_of_nonneg_right ht hx.le]
    have h4 : y ≤ 8*a*x := by
      linarith only [h2,mul_le_mul_of_nonneg_right he hy.le,
        mul_le_mul_of_nonneg_right hu (mul_nonneg ha hx.le)]
    refine le_of_mul_le_mul_right (h3.trans ?_) hx
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*a)).trans_eq (by ring)
  have he' : t ≤ 4*a := by
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge he) (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_right hl ha]
  nlinarith only [he',ht,sq_nonneg (4*a-1),sq_nonneg a]

theorem compare (he : 0 < ε) (hf : 32*ε ≤ ‖k-i‖)
    (ht : T ⊆ E) (hd : ∀ j ∈ T, ‖i-j‖ ≤ ε)
    (hn : E.card < n+n) (hm : T.card ≤ n) (ha : 0 ≤ a)
    (h1 : ∀ r < n, ‖(segment E i k).coeff r‖ ≤ a * weight ε E k)
    (h2 : ∀ r < n, ‖(segment E k i).coeff r‖ ≤ a * weight ε E i) :
    2^T.card ≤ 64*a^2 := by
  have h3 := local_bound he hf ht hd hn ha h1 h2
  rw [norm_sub_rev] at hf
  have h4 := local_bound he hf (empty_subset E) (by simp) hn ha h2 h1
  rw [card_empty,pow_zero,one_mul] at h4
  refine absorb ha (weight_pos he _ _) (weight_pos he _ _)
    (one_le_pow₀ (by norm_num)) ?_ (pow_le_one₀ (by norm_num) (by norm_num)) h3 h4
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
    (by positivity : (0:ℝ) ≤ (1/2)^n)).trans_eq ?_
  rw [← mul_pow]; norm_num

#print axioms absorb
#print axioms compare
end
end GrowthGrid
