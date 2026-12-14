import GrowthMubPhase

/-! Every slope gives one orthonormal basis. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

include hχ in
theorem phase_sum (a u v : K) :
    ∑ b, phase χ (a,b) (u,v) = if u = v then (n:ℂ) else 0 := by
  simp only [phase,freq,AddChar.map_add_eq_mul,← Finset.mul_sum,
    AddChar.sum_mulShift _ hχ,sub_eq_zero]
  by_cases h : u = v
  · simp [h]
  simp [h]

omit [Field K] [Fintype K] [DecidableEq K] in
theorem weight_diag (u : K → ℂ) (x : K) : weight u (x,x) = ((‖u x‖^2:ℝ):ℂ) := by
  exact (mul_comm _ _).trans (mul_star _)

include hχ in
theorem basis (a : K) (u : K → ℂ) (hu : ∑ x, ‖u x‖^2 = 1) :
    ∑ b, transition u (chirp χ (a,b)) = 1 := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (n:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (card_pos (K:=K)).ne')
  rw [Complex.ofReal_sum,sum_mul]
  simp_rw [expand,score]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [phase_sum χ hχ,mul_ite,mul_zero,Fintype.sum_ite_eq,weight_diag]
  rw [← sum_mul,← Complex.ofReal_sum,hu]

include hχ in
theorem total (u : K → ℂ) (hu : ∑ x, ‖u x‖^2 = 1) :
    ∑ t, transition u (chirp χ t) = n := by
  rw [Fintype.sum_prod_type]
  simp [basis χ hχ _ u hu]

omit [DecidableEq K] in
theorem overlaps (i j : K × K) :
    (transition (chirp χ i) (chirp χ j):ℂ) * (n:ℂ)^2 =
      ∑ e, phase χ (j.1-i.1,j.2-i.2) e := by
  rw [pow_two,← mul_assoc,expand,score,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  have hh : weight (chirp χ i) e * (n:ℂ) = star (phase χ i e) := by
    rcases e with ⟨x,y⟩
    rw [← point,star_mul,star_mul,star_star]
    simp only [weight]
    rw [show star (n:ℂ) = (n:ℂ) by simp]
    ring
  rw [mul_right_comm,hh,mul_comm,phase,phase,phase,diff]
  congr 1
  dsimp
  ring

include hχ in
theorem ortho (a i j : K) (h : i ≠ j) :
    transition (chirp χ (a,i)) (chirp χ (a,j)) = 0 := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero 2
    (show (n:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (card_pos (K:=K)).ne'))
  rw [overlaps,Fintype.sum_prod_type]
  dsimp
  rw [sub_self]
  have hh (x : K) :
      ∑ y, phase χ (0,j-i) (x,y) = 0 := by
    have he (y : K) : phase χ (0,j-i) (x,y) = χ ((j-i)*x) * χ (y*(i-j)) := by
      rw [← AddChar.map_add_eq_mul,phase,freq]
      congr 1
      dsimp
      ring
    simp_rw [he,← Finset.mul_sum,AddChar.sum_mulShift _ hχ]
    simp [sub_ne_zero.mpr h]
  simp [hh]

#print axioms basis
#print axioms total
#print axioms ortho
end
end GrowthMub
