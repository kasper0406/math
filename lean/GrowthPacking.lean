import Mathlib.LinearAlgebra.Lagrange
import GrowthExact

/-! A single branch of the interpolation in Lemma 3.4 of Pass.
The tangent test has complementary Lagrange weights. -/

namespace GrowthPacking
open Polynomial Finset
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

def cardPoly (𝕜 : Type*) [RCLike 𝕜] (S : Finset ℕ) (j : ℕ) : 𝕜[X] :=
  Lagrange.basis S (fun x => (x:𝕜)) j

variable {A U S : Finset ℕ} {i k : ℕ}

theorem node (hi : i ∈ S) : eval (i:𝕜) (cardPoly 𝕜 S i) = 1 :=
  Lagrange.eval_basis_self Nat.cast_injective.injOn hi

theorem off (hik : k ≠ i) (hi : i ∈ S) : eval (i:𝕜) (cardPoly 𝕜 S k) = 0 :=
  Lagrange.eval_basis_of_ne hik hi

theorem card_degree (hi : i ∈ S) : (cardPoly 𝕜 S i).natDegree = S.card - 1 :=
  Lagrange.natDegree_basis Nat.cast_injective.injOn hi

theorem factor (hd : Disjoint A U) (hi : i ∈ A) (hk : k ∈ U) :
    (X-C (i:𝕜)) * cardPoly 𝕜 A i * cardPoly 𝕜 U k =
      C (((k:𝕜)-i) * eval (k:𝕜) (cardPoly 𝕜 A i)) * cardPoly 𝕜 (A ∪ U) k := by
  have ha := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have hu := card_pos.mpr (show U.Nonempty from ⟨k,hk⟩)
  have hs : k ∈ A ∪ U := mem_union_right _ hk
  apply eq_of_degrees_lt_of_eval_index_eq (ι:=ℕ) (A ∪ U)
    (v:= fun x => (x:𝕜)) Nat.cast_injective.injOn
  · apply lt_of_le_of_lt degree_le_natDegree
    norm_cast
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)) ?_
    rw [natDegree_X_sub_C,card_degree hi,card_degree hk,card_union_of_disjoint hd]
    omega
  · apply lt_of_le_of_lt degree_le_natDegree
    norm_cast
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C,card_degree hs,card_union_of_disjoint hd]
    omega
  intro j hj
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  by_cases h : k = j
  · subst j
    rw [node hk,node hs]
  rw [off h hj,mul_zero]
  rcases mem_union.mp hj with hj|hj
  · by_cases g : i = j
    · subst j; rw [sub_self,zero_mul,zero_mul]
    rw [off g hj,mul_zero,zero_mul]
  rw [off h hj,mul_zero]

def tangent (𝕜 : Type*) [RCLike 𝕜] (A S : Finset ℕ) (i k : ℕ) : 𝕜 :=
  (((k:𝕜)-i) * eval (k:𝕜) (cardPoly 𝕜 A i)) *
    eval (i:𝕜) (derivative (cardPoly 𝕜 S k))

theorem complement (hd : Disjoint A U) (hi : i ∈ A) (hk : k ∈ U) :
    tangent 𝕜 A (A ∪ U) i k = eval (i:𝕜) (cardPoly 𝕜 U k) := by
  have h := congrArg (fun p : 𝕜[X] => eval (i:𝕜) (derivative p)) (factor hd hi hk)
  simpa only [tangent,derivative_mul,map_sub,derivative_X,derivative_C,eval_add,eval_mul,
    eval_sub,eval_C,eval_X,eval_one,eval_zero,node hi,sub_self,sub_zero,zero_mul,mul_one,
    one_mul,add_zero,zero_add] using h.symm

#print axioms complement
end
end GrowthPacking
