import GrowthMubBlock
import GrowthOrbitShift

/-! Orthogonal deletion of the diagonal in cyclic matrix legs. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)

def off (A : Matrix K K ℂ) : Matrix K K ℂ := of fun i j => if i=j then 0 else A i j

omit [Field K] in
theorem off_trace (A B : Matrix K K ℂ) :
    ((off A)ᴴ * B).trace = ((off A)ᴴ * off B).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,off,of_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  split <;> simp

omit [Field K] in
theorem off_trace_sub (A B : Matrix K K ℂ) :
    ((off A)ᴴ * off B).trace = (Aᴴ * B).trace - ∑ i, star (A i i) * B i i := by
  rw [← off_trace]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,off,of_apply]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hd : star (A j j) * B j j = ∑ i, if i=j then star (A i j) * B i j else 0 := by simp
  rw [hd,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

omit [Field K] in
theorem off_norm_sub (A : Matrix K K ℂ) : ‖off A‖^2 = ‖A‖^2 - ∑ i, ‖A i i‖^2 := by
  rw [frob,frob,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : ‖A i i‖^2 = ∑ j, if i=j then ‖A i j‖^2 else 0 := by simp
  rw [hd,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [off,of_apply]
  split <;> simp

theorem off_leg (i j : K × K) :
    ‖off (leg (chirp χ i) (chirp χ j))‖^2 = 1 - 1/n := by
  rw [off_norm_sub,leg_unit _ _ (unit χ i) (unit χ j),one_pow]
  simp only [leg,vecMulVec_apply,norm_mul,norm_star,mul_pow,size,sum_const,card_univ,nsmul_eq_mul]
  have hn := card_pos (K:=K)
  field_simp

#print axioms off_trace
#print axioms off_leg
end
end GrowthMub
