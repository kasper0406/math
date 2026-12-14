import GrowthGridCompare

/-! Separate one node of an arbitrary small group. Keep the product
of its distances in the estimate, so near collisions incur no extra loss. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}

def isolate (H : Finset K) := ∏ j ∈ H, (X-C j)

def budget (ε : ℝ) (H : Finset K) (k : K) := ∏ j ∈ H, (‖k-j‖ + 64*ε)

omit [DecidableEq K] in
theorem degree_isolate (H : Finset K) : (isolate H).natDegree ≤ H.card := by
  refine (natDegree_prod_le _ _).trans ?_
  simp

omit [DecidableEq K] in
theorem isolate_zero {j : K} (hj : j ∈ H) : eval j (isolate H) = 0 := by
  rw [isolate,eval_prod]
  exact prod_eq_zero hj (by simp)

omit [DecidableEq K] in
theorem isolate_bound (H : Finset K) {x : K} (hx : ‖x-k‖ ≤ 64*ε) :
    ‖eval x (isolate H)‖ ≤ budget ε H k := by
  rw [isolate,eval_prod,norm_prod,budget]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [eval_sub,eval_X,eval_C,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub x k j).trans (add_le_add hx le_rfl)

omit [DecidableEq K] in
theorem norm_isolate (H : Finset K) (k : K) :
    ‖eval k (isolate H)‖ = ∏ j ∈ H, ‖k-j‖ := by
  simp only [isolate,eval_prod,norm_prod,eval_sub,eval_X,eval_C]

omit [DecidableEq K] in
theorem isolate_pos (hk : k ∉ H) : 0 < ‖eval k (isolate H)‖ := by
  rw [norm_isolate]
  exact prod_pos fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hk (h ▸ hj)))

omit [DecidableEq K] in
theorem compensate (he : 0 < ε) (hs : H ⊆ E) (hh : H.card ≤ d) (k : K) :
    budget ε H k * ‖∏ j ∈ E, (k-j)‖ ≤
      ‖eval k (isolate H)‖ * (65^d * weight ε E k) := by
  classical
  have ha : budget ε H k ≤ 65^d * weight ε H k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 65) hh) (weight_pos he _ _).le)
    rw [budget,weight,← prod_const,← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    linarith only [le_max_left ε ‖k-j‖,le_max_right ε ‖k-j‖]
  have hb : ∏ j ∈ E \ H, ‖k-j‖ ≤ weight ε (E \ H) k :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right _ _)
  rw [norm_prod,norm_isolate,← prod_sdiff hs (f:=fun j => ‖k-j‖)]
  have hw : weight ε E k = weight ε (E \ H) k * weight ε H k := (prod_sdiff hs).symm
  rw [hw]
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_right hb
    (prod_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (by positivity) (weight_pos he _ _).le)).trans_eq ?_
  ring

#print axioms compensate
#print axioms isolate_bound
end
end GrowthGrid
