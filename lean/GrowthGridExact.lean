import GrowthGridShared

/-! Identification with cleared interpolation coefficients and
exact cancellation when all the nodes are merged. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}
variable [DecidableEq K] {E T : Finset K} {ε : ℝ}

theorem jet_coeff (S : Finset K) (i k : K) (r : ℕ) :
    jet S i k r = ((Lagrange.basis S id k).comp (C i+X)).coeff (r+1) * (k-i)^(r+1) := by
  rw [← comp_C_mul_X_coeff,comp_assoc,add_comp,C_comp,X_comp]
  rfl

theorem cleared (S : Finset K) (i k : K) (r : ℕ) (P R : K[X]) :
    (C (eval k P * (k-i)^(r+1)) * (Lagrange.basis S id k).comp (C i+X) +
      X^(r+2)*R).coeff (r+1) = jet S i k r * eval k P := by
  rw [coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_right (by omega : ¬r+2 ≤ r+1),jet_coeff]
  ring

theorem together (hi : i ∈ S) (P : K[X]) (r : ℕ) (hd : P.natDegree+(r+1) < S.card) :
    output S i (fun _ => 1) P r = eval i P := by
  let Q := P * (X-C i)^(r+1)
  have he : Q.degree < ↑S.card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    norm_cast
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact hd
  have hh := congrArg (fun F : K[X] => (F.comp (C i+X)).coeff (r+1))
    (Lagrange.eq_interpolate (v:=id) Function.injective_id.injOn he)
  have hv : (Q.comp (C i+X)).coeff (r+1) = eval i P := by
    rw [show Q = _ from rfl,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
      add_sub_cancel_left,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,
      coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
  rw [hv,Lagrange.interpolate_apply,Polynomial.sum_comp,finsetSum_coeff] at hh
  rw [hh,← add_sum_erase _ _ hi]
  have hz : eval i Q = 0 := by simp [Q]
  simp only [id_eq,C_mul_comp,coeff_C_mul,hz,zero_mul,zero_add]
  refine sum_congr rfl fun k _ => ?_
  simp only [jet_coeff,Q,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  ring

#print axioms jet_coeff
#print axioms cleared
#print axioms together
end
end GrowthGrid
