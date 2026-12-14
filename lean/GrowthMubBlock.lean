import GrowthMubQuadratic
import GrowthOrbitBlock

/-! Block energy averaged over all n(n+1) test vectors. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (F : Matrix (K × K × K) (K × K × K) ℂ)

def axis (j : K) (k : K) : ℂ := if j=k then 1 else 0
def entry (a b : K × K) (e : K × K) := F (e.2,a) (e.1,b)
def wireTrace : Matrix (K × K) (K × K) ℂ := of fun a b => ∑ j, F (j,a) (j,b)

omit [Field K] in
theorem axis_unit (j : K) : ∑ k, ‖axis j k‖^2 = (1:ℝ) := by
  simp [axis,apply_ite norm]

omit [Field K] in
theorem axis_block (j : K) (a b : K × K) : block F (axis j) a b = F (j,a) (j,b) := by
  simp [block,axis,ite_mul,mul_ite]

omit [Field K] [DecidableEq K] in
theorem entry_read (a b : K × K) (u : K → ℂ) : block F u a b = read (entry F a b) u := by
  rw [block,of_apply,read,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold entry
  dsimp
  ring

include hχ h in
theorem entry_energy (a b : K × K) :
    ∑ t, ‖block F (chirp χ t) a b‖^2 + ∑ j, ‖block F (axis j) a b‖^2 =
      (∑ x, ∑ y, ‖F (x,a) (y,b)‖^2) + ‖wireTrace F a b‖^2 := by
  simp_rw [axis_block,entry_read]
  rw [sum_comm (f:=fun x y => ‖F (x,a) (y,b)‖^2)]
  exact quadratic χ hχ h (entry F a b)

theorem frob {I : Type} [Fintype I] (A : Matrix I I ℂ) :
    ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

omit [Field K] in
theorem unfold_norm :
    ‖F‖^2 = ∑ a, ∑ b, ∑ x, ∑ y, ‖F (x,a) (y,b)‖^2 := by
  rw [frob,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]

omit [Field K] in
theorem block_norm {T : Type} [Fintype T] (v : T → K → ℂ) :
    ∑ t, ‖block F (v t)‖^2 = ∑ a, ∑ b, ∑ t, ‖block F (v t) a b‖^2 := by
  simp_rw [frob]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

include hχ h in
theorem block_energy :
    ∑ t, ‖block F (chirp χ t)‖^2 + ∑ j, ‖block F (axis j)‖^2 = ‖F‖^2 + ‖wireTrace F‖^2 := by
  rw [block_norm,block_norm,unfold_norm,frob (wireTrace F),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun b _ => entry_energy χ hχ h F a b

#print axioms block_energy
end
end GrowthMub
