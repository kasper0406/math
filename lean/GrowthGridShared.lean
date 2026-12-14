import GrowthGridPrice

/-! Any nested real or complex grid, target-dependent groups, and
one charge per product shared across all groups, powers and targets. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}
variable {G τ : Type*} [Fintype G] [Fintype τ] {u : G → K → K → K}
variable (A : Finset K) (x : τ → K → K) (y : τ → K → Fin A.card → K)
    (c : τ → G → K → K)
variable {v : Fin A.card → K}

def realizes (S : Finset K) (u : G → K → K → K) (v : Fin A.card → K) :=
  ∀ i ∈ A, ∀ g, ∀ r < A.card-1, ∀ P : K[X], P.natDegree < A.card →
    ∑ t, (∑ j ∈ A, x t j * eval j P) * (∑ j, y t i j * (v j)^(r+1)) * c t g i =
      output S i (u g i) P r

omit [Fintype G] in
theorem realize_limit (hv : ∀ j, ‖v j‖ ≤ 1) (hf : realizes A x y c S u v)
    (hi : i ∈ A) (g : G) : limited S A (A.card-1) i (u g i) (part A x y c g i) := by
  constructor
  · unfold part len second
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  intro r hr P hp R hR hb
  rw [← hf i hi g r hr P hp]
  refine (norm_sum_le _ _).trans ?_
  rw [part,Finset.mul_sum,sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (bilinear A (x t) (fun j => eval j P) hR hb) (right A (y t) hi hv r)
    (norm_nonneg _) (by unfold len; positivity)) (norm_nonneg _)).trans_eq ?_
  calc
    _ = (Real.sqrt A.card)^2 * (len A (x t) * second A (y t) * ‖c t g i‖) * R := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem shared (ha : 2 ≤ A.card) (hs : A ⊆ S) (hn : S.card < 2*A.card)
    (hw : d < A.card) (hu : groups S A d u) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : realizes A x y c S u v) :
    (2:ℝ)^(A.card / 8464) ≤ 128 *
      (65^d * ((A.card:ℝ) * (Real.sqrt (Fintype.card G) * price A x y c)))^2 := by
  have hp : 0 ≤ price A x y c := by
    unfold price len second third
    exact sum_nonneg fun _ _ => by positivity
  exact rate ha hs hn hw hu (by positivity) (fun _ hi => realize_limit A x y c hv hf hi)
    (fun _ hi => parts A x y c hi)

#print axioms realize_limit
#print axioms shared
end
end GrowthGrid
