import GrowthOrbitRepair
import GrowthOrbitModel
import GrowthMubSharp

/-! Removing the diagonal of each leg yields a dictionary with small
pairwise inner products and a uniform bound on the sum of squares. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
local notation "n" => (Fintype.card K:ℝ)
local notation "m" => (Fintype.card J:ℝ)
local notation "R" => (m*n^2)
local notation "D" => J × K × K
local notation "L" => Matrix K K ℂ
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
variable (χ : AddChar K ℂ) (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (X Y Z : J → K)
local notation "f" => family (chirp χ)

def raw (t : D) := leg (f X t) (f Y t)
def dict (t : D) := off (raw χ X Y t)

omit [Fintype J] in
theorem raw_unit (t : D) : ‖raw χ X Y t‖ = 1 :=
  leg_unit _ _ (GrowthMub.unit χ _) (GrowthMub.unit χ _)

omit [Fintype J] in
theorem dict_norm (t : D) : ‖dict χ X Y t‖^2 = 1-1/n := off_leg χ _ _

include hχ h in
theorem frame_bound (hi : Function.Injective (fun j => X j - Y j)) :
    GrowthBasis.Dual.Frame (dict χ X Y) (1/n) m := by
  refine ⟨by positivity,fun t => ?_,off_sharp χ hχ h X Y hi,off_bessel χ hχ h X Y⟩
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [dict_norm,one_pow]
  exact sub_le_self _ (by positivity)

include hχ h in
theorem sees (hi : Function.Injective (fun j => X j - Y j)) (t : D) :
    Hit (dict χ X Y) (raw χ X Y t) t (1/n) (1-1/n) := by
  have hh (s) : ((dict χ X Y s)ᴴ * raw χ X Y t).trace =
      ((dict χ X Y s)ᴴ * dict χ X Y t).trace := off_trace _ _
  refine ⟨?_,fun s hs => (hh s ▸ (frame_bound χ hχ h X Y hi).pair s t hs)⟩
  rw [hh,trace_mul_comm,square_trace,dict_norm]
  rfl

omit [Fintype J] in
theorem unmask (t : D) (A : L) (ha : ‖A‖=1) :
    ‖((dict χ X Y t)ᴴ * A).trace - ((raw χ X Y t)ᴴ * A).trace‖ ≤ Real.sqrt (1/n) := by
  let W := raw χ X Y t
  have he : ‖off W - W‖ = Real.sqrt (1/n) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),GrowthAlignment.rowSquare]
    have hh (i : K) : ∑ j, ‖(off W - W) i j‖^2 = (1/n)^2 := by
      rw [sum_eq_single i]
      · simp only [Matrix.sub_apply,off,of_apply,ite_true,zero_sub,norm_neg]
        rw [show ‖W i i‖ = 1/n from leg_diag χ _ _ _]
      · intro j _ hj
        simp [off,Ne.symm hj]
      simp
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
    have hn : 0 < n := by positivity
    field_simp
  rw [← trace_sub,← Matrix.sub_mul,← conjTranspose_sub]
  exact (GrowthBasis.Dual.trace_bound _ _).trans_eq (by rw [ha,mul_one];exact he)

#print axioms frame_bound
#print axioms sees
#print axioms unmask
end
end GrowthOrbit
