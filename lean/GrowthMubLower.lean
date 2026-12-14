import GrowthMubBlock

/-! A uniform error lower bound for contractions on a single wire. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)
variable (F : Matrix (K × K × K) (K × K × K) ℂ)

variable (ht : F.trace = (Fintype.card K:ℂ)^3) {e : ℝ}

omit [Field K] in
theorem test_error (u : K → ℂ) (hu : ∑ x, ‖u x‖^2 = (1:ℝ))
    (he : ‖block F u - 1‖ ≤ e) : ‖block (F-1) u‖^2 ≤ e^2 := by
  rw [block_sub,block_one,hu,Complex.ofReal_one,one_smul]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

include hχ h ht in
theorem finite_lower
    (hc : ∀ t, ‖block F (chirp χ t) - 1‖ ≤ e)
    (ha : ∀ j, ‖block F (axis j) - 1‖ ≤ e) :
    n^6 ≤ F.rank * (n*(n+1)*e^2 + n^3) := by
  have hb := add_le_add
    (sum_le_sum (s:=univ) (fun t _ => test_error F _ (unit χ t) (hc t)))
    (sum_le_sum (s:=univ) (fun j _ => test_error F _ (axis_unit j) (ha j)))
  rw [block_energy χ hχ h] at hb
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at hb
  refine (global_error F ht).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith only [hb,sq_nonneg ‖wireTrace (F-1)‖]

include h ht in
theorem lower (he : ∀ u : K → ℂ, (∑ x, ‖u x‖^2) = 1 → ‖block F u - 1‖ ≤ e) :
    n^6 ≤ F.rank * (n*(n+1)*e^2 + n^3) := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hp : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  exact finite_lower ψ hp h F ht (fun t => he _ (unit ψ t)) (fun j => he _ (axis_unit j))

#print axioms finite_lower
#print axioms lower
end
end GrowthMub
