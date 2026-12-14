import GrowthPackingSharedRate

/-! Full recombination passes all polynomial left-input tests. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

theorem action_coeff (P : 𝕜[X]) (v : ℕ → 𝕜) (R : ℕ → 𝕜[X]) (w d i : ℕ) :
    action w d i v P = ∑ k ∈ grid w d, v k *
      (C (((k:𝕜)-i) * eval (k:𝕜) P) *
        (cardPoly 𝕜 (grid w d) k).comp (C (i:𝕜)+X) + X^2*R k).coeff 1 := by
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_add,coeff_C_mul,shift,coeff_X_pow_mul',ite_eq_right (by decide : ¬2 ≤ 1),add_zero]

theorem full_action (P : 𝕜[X]) (hp : P.natDegree < w) (i d : ℕ) :
    action w d i (fun _ => 1) P = eval (i:𝕜) P := by
  have he : ((X - C (i:𝕜)) * P).degree < ↑(grid w d).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    norm_cast
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_sub_C,grid,card_range]
    omega
  have hh := congrArg (fun Q : 𝕜[X] => eval (i:𝕜) (derivative Q))
    (Lagrange.eq_interpolate (v:=fun j : ℕ => (j:𝕜)) Nat.cast_injective.injOn he)
  rw [Lagrange.interpolate_apply] at hh
  simpa only [action,cardPoly,derivative_sum,eval_finsetSum,derivative_C_mul,eval_mul,
    derivative_mul,map_sub,derivative_X,derivative_C,eval_add,eval_sub,eval_X,eval_one,eval_C,
    eval_zero,one_mul,sub_self,sub_zero,zero_mul,add_zero,zero_add] using hh.symm

def output (𝕜 : Type*) [RCLike 𝕜] (w : ℕ) (t : ↥(targets w)) (_ : Unit) :=
  selector 𝕜 w () t

theorem full_realizes (𝕜 : Type*) [RCLike 𝕜] (hw : 1 < w) (d : ℕ) :
    Realizes (selector 𝕜 w ()) (middle 𝕜 w ()) (output 𝕜 w) d (fun _ _ _ => 1) := by
  intro g i hi P hp
  rw [full_action P hp,sum_eq_single (⟨i,hi⟩ : ↥(targets w))]
  · rw [slope,sum_eq_single (⟨1,hw⟩ : Fin w)]
    · simp [leftEval,output,selector,middle,ite_mul,hi]
    · intro j _ hj
      have h : j.val ≠ 1 := fun hh => hj (Fin.ext hh)
      simp [middle,h]
    simp
  · intro j _ hj
    have h : j.val ≠ i := fun hh => hj (Subtype.ext hh)
    simp [output,selector,h]
  simp

theorem full_price (𝕜 : Type*) [RCLike 𝕜] (hw : 1 < w) :
    sharedPrice (selector 𝕜 w ()) (middle 𝕜 w ()) (output 𝕜 w) = w := by
  have he := dense_price 𝕜 hw
  rw [pooledPrice,Fintype.sum_unique] at he
  refine Eq.trans ?_ he
  unfold sharedPrice
  refine sum_congr rfl fun t _ => ?_
  rw [decoder,Fintype.sum_unique,Real.sqrt_sq (by unfold outer; positivity)]
  rfl

#print axioms action_coeff
#print axioms full_action
#print axioms full_realizes
#print axioms full_price
end
end GrowthPacking
