import GrowthGridSegment

/-! Regularize all small distances at the same scale. The Mahler
bound detects clusters without dividing by the closest spacing. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable {E T : Finset K} {ε : ℝ}

def weight (ε : ℝ) (E : Finset K) (i : K) := ∏ j ∈ E, max ε ‖i-j‖

theorem weight_pos (he : 0 < ε) (E : Finset K) (i : K) : 0 < weight ε E i :=
  prod_pos fun _ _ => lt_of_lt_of_le he (le_max_left _ _)

theorem cluster (he : 0 < ε) (hf : 32*ε ≤ ‖k-i‖)
    (ht : T ⊆ E) (hd : ∀ j ∈ T, ‖i-j‖ ≤ ε) (hn : E.card < n) :
    2^T.card * weight ε E i ≤ mass (1/16) n (segment E i k) := by
  classical
  have hp : ∏ j ∈ E, (if j ∈ T then (2:ℝ) else 1) = 2^T.card := by
    rw [← prod_filter,show E.filter (· ∈ T) = T by ext j; simp; exact fun h => ht h,
      prod_const]
  rw [← hp,weight,← prod_mul_distrib]
  refine le_trans ?_ (mahler (fun _ => k-i) (fun j => i-j) hn)
  unfold size
  refine prod_le_prod₀ (fun j _ => mul_nonneg (by split <;> norm_num) (le_trans he.le
    (le_max_left _ _))) (fun j _ => ?_)
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj,max_eq_left (hd j hj)]
    exact le_trans (by linarith only [hf] : 2*ε ≤ ‖k-i‖/16) (le_max_left _ _)
  rw [ite_eq_right hj,one_mul]
  exact max_le_max (by linarith only [he,hf]) le_rfl

theorem local_bound (he : 0 < ε) (hf : 32*ε ≤ ‖k-i‖)
    (ht : T ⊆ E) (hd : ∀ j ∈ T, ‖i-j‖ ≤ ε)
    (hn : E.card < n+n) (ha : 0 ≤ a)
    (h1 : ∀ r < n, ‖(segment E i k).coeff r‖ ≤ a * weight ε E k)
    (h2 : ∀ r < n, ‖(segment E k i).coeff r‖ ≤ a * weight ε E i) :
    2^T.card * weight ε E i ≤ 2*(a * weight ε E k) +
      (1/2:ℝ)^n * (2*(a * weight ε E i)+2*(a * weight ε E k)) := by
  refine (cluster he hf ht hd hn).trans (hermite (by omega)
    ((degree_product _ _ _).trans_lt hn) (mul_nonneg ha (weight_pos he _ _).le)
    (mul_nonneg ha (weight_pos he _ _).le) h1 ?_)
  rw [flip]
  exact h2

#print axioms cluster
#print axioms local_bound
end
end GrowthGrid
