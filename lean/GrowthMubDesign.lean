import GrowthMubKernel

/-! The exact collision identity, including the coordinate basis. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

variable (h : (2:K) ≠ 0)
variable (u : K → ℂ) (hu : ∑ x, ‖u x‖^2 = 1)

omit [Field K] [Fintype K] [DecidableEq K] in
theorem abs_weight (x y : K) :
    weight u (x,y) * star (weight u (x,y)) = ((‖u x‖^2 * ‖u y‖^2 : ℝ):ℂ) := by
  rw [mul_star,weight,norm_mul,norm_star,mul_pow]

include hu h in
theorem row (x y : K) :
    (∑ f, if freq (x,y) = freq f then weight u (x,y) * star (weight u f) else 0) =
      (((‖u x‖^2 * ‖u y‖^2) + (if x=y then ‖u x‖^2 - (‖u x‖^2)^2 else 0) : ℝ):ℂ) := by
  by_cases hh : x=y
  · subst y
    have hz (a b : K) : freq (x,x) = freq (a,b) ↔ a=b := by
      simp only [freq,Prod.mk.injEq,sub_self,eq_comm (a:=(0:K)),sub_eq_zero]
      exact ⟨fun h => h.2,fun h => ⟨by rw [h],h⟩⟩
    rw [Fintype.sum_prod_type]
    simp only [hz,Fintype.sum_ite_eq,weight_diag,ite_true]
    rw [← Finset.mul_sum,← star_sum,← Complex.ofReal_sum,hu]
    push_cast
    rw [star_one]
    ring
  rw [sum_eq_single (x,y)]
  · rw [ite_eq_left rfl,abs_weight,ite_eq_right hh,add_zero]
  · intro f _ hf
    exact ite_eq_right (fun he => hf (injective_off h _ _ hh he).symm)
  simp

include hu hχ h in
theorem design :
    ∑ t, transition u (chirp χ t)^2 + ∑ x, (‖u x‖^2)^2 = 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,energy χ hχ,Fintype.sum_prod_type]
  simp_rw [row h u hu]
  simp only [← Complex.ofReal_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Fintype.sum_ite_eq,hu,mul_one,sum_sub_distrib]
  push_cast
  ring

include hu hχ h in
theorem collision :
    ∑ t, transition u (chirp χ t)^2 ≤ 2 := by
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    (design χ hχ h u hu).le

#print axioms design
#print axioms collision
end
end GrowthMub
