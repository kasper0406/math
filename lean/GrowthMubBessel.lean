import GrowthMubOff

/-! Outside the diagonal each shift contributes an exact Parseval identity.
Translations in the two factors multiply the matrix entries by harmless phases. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)

omit [DecidableEq K] in
theorem offset (a b c x : K) :
    chirp χ (a,c+b) x = chirp χ (a,b) x * χ (c*x) := by
  simp only [chirp]
  rw [add_comm c b,add_mul,←add_assoc,AddChar.map_add_eq_mul,div_mul_eq_mul_div]

variable {J : Type} [Fintype J] (X Y : J → K)
local notation "f" => family (chirp χ)
local notation "D" => J × K × K

variable (Z : Matrix K K ℂ)

def shifted (j : J) (e : K × K) := off Z e.2 e.1 * star (χ (X j * e.2)) * χ (Y j * e.1)

omit [Fintype J] in
theorem read_shifted (j : J) (q : K × K) :
    ((off (leg (f X (j,q)) (f Y (j,q))))ᴴ * Z).trace =
      read (shifted χ X Y Z j) (chirp χ q) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,read,
    Fintype.sum_prod_type,shifted,off,of_apply,leg,vecMulVec_apply,family,offset]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  split
  · simp
  rw [star_mul,star_star,star_mul]
  ring

include hχ h in
omit [Fintype J] in
theorem off_parseval (j : J) :
    ∑ q : K × K, ‖((off (leg (f X (j,q)) (f Y (j,q))))ᴴ * Z).trace‖^2 =
      ‖off Z‖^2 := by
  simp_rw [read_shifted]
  have hq := quadratic χ hχ h (shifted χ X Y Z j)
  have he (x : K) : shifted χ X Y Z j (x,x) = 0 := by simp [shifted,off]
  simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero] at hq
  rw [hq,frob,sum_comm]
  simp only [shifted,norm_mul,norm_star,AddChar.norm_apply,mul_one]

include hχ h in
theorem off_identity :
    ∑ t : D, ‖((off (leg (f X t) (f Y t)))ᴴ * Z).trace‖^2 =
      (Fintype.card J:ℝ) * ‖off Z‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [off_parseval χ hχ h X Y Z,sum_const,card_univ,nsmul_eq_mul]

include hχ h in
theorem off_bessel :
    ∑ t : D, ‖((off (leg (f X t) (f Y t)))ᴴ * Z).trace‖^2 ≤
      (Fintype.card J:ℝ) * ‖Z‖^2 := by
  rw [off_identity χ hχ h,off_norm_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

#print axioms off_identity
#print axioms off_bessel
end
end GrowthMub
