import GrowthMubKernel

/-! Quadratic measurements of a general complex matrix. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

variable (h : (2:K) ≠ 0)
variable (P : K × K → ℂ)

def read (u : K → ℂ) : ℂ := ∑ e, P e * (u e.1 * star (u e.2))

include hχ in
theorem read_energy :
    ((∑ t, ‖read P (chirp χ t)‖^2:ℝ):ℂ) =
    ∑ e, ∑ f, if freq e = freq f then P e * star (P f) else 0 := by
  have hn : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (card_pos (K:=K)).ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  have he (t : K × K) :
      ((‖read P (chirp χ t)‖^2:ℝ):ℂ) * (n:ℂ)^2 =
        (∑ e, P e * phase χ t e) * star (∑ e, P e * phase χ t e) := by
    have hh : read P (chirp χ t) * (n:ℂ) = ∑ e, P e * phase χ t e := by
      rw [read,sum_mul]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_assoc,point]
    rw [← hh,star_mul,show star (n:ℂ) = (n:ℂ) by simp,← mul_star]
    ring
  rw [Complex.ofReal_sum,sum_mul]
  simp_rw [he,star_sum,Finset.sum_mul,Finset.mul_sum,star_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [show ∀ t, P e * phase χ t e * (star (phase χ t f) * star (P f)) =
      P e * star (P f) * (phase χ t e * star (phase χ t f)) by intro t; ring]
  rw [← Finset.mul_sum,orthogonal χ hχ]
  split <;> simp

include h in
theorem read_row (x y : K) :
    (∑ f, if freq (x,y) = freq f then P (x,y) * star (P f) else 0) =
      ((‖P (x,y)‖^2:ℝ):ℂ) +
        (if x=y then P (x,x) * star (∑ j, P (j,j)) - ((‖P (x,x)‖^2:ℝ):ℂ) else 0) := by
  by_cases hh : x=y
  · subst y
    have hz (a b : K) : freq (x,x) = freq (a,b) ↔ a=b := by
      simp only [freq,Prod.mk.injEq,sub_self,eq_comm (a:=(0:K)),sub_eq_zero]
      exact ⟨fun h => h.2,fun h => ⟨by rw [h],h⟩⟩
    rw [Fintype.sum_prod_type]
    simp only [hz,Fintype.sum_ite_eq,ite_true]
    rw [← Finset.mul_sum,← star_sum]
    ring
  rw [sum_eq_single (x,y)]
  · rw [ite_eq_left rfl,mul_star,ite_eq_right hh,add_zero]
  · intro f _ hf
    exact ite_eq_right (fun he => hf (injective_off h _ _ hh he).symm)
  simp

include hχ h in
theorem quadratic :
    ∑ t, ‖read P (chirp χ t)‖^2 + ∑ j, ‖P (j,j)‖^2 =
      (∑ x, ∑ y, ‖P (x,y)‖^2) + ‖∑ x, P (x,x)‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,read_energy χ hχ,Fintype.sum_prod_type]
  simp_rw [read_row h P]
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,sum_sub_distrib,← sum_mul,
    mul_star,Complex.ofReal_sum,Complex.ofReal_add]
  ring

#print axioms quadratic
end
end GrowthMub
