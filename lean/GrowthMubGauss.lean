import GrowthMubLine

/-! Quadratic differences have a linear phase in the starting point. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

variable (h : (2:K) ≠ 0)

include hχ h in
theorem gauss (a b : K) (ha : a ≠ 0) : ∑ e, phase χ (a,b) e = (n:ℂ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hs (y : K) :
      ∑ x, phase χ (a,b) (x,y) = ∑ z, χ (a*z^2 + b*z) * χ (y*(2*a*z)) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => phase χ (a,b) (x,y))]
    refine sum_congr rfl fun z _ => ?_
    rw [← AddChar.map_add_eq_mul,phase,freq]
    congr 1
    change a * ((z+y)^2-y^2) + b * (z+y-y) = _
    ring
  simp_rw [hs]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,AddChar.sum_mulShift _ hχ]
  simp [mul_eq_zero,h,ha]

include hχ h in
theorem distinct (i j : K × K) (hi : i.1 ≠ j.1) :
    transition (chirp χ i) (chirp χ j) = 1/n := by
  have hn : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (card_pos (K:=K)).ne'
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [overlaps,gauss χ hχ h _ _ (sub_ne_zero.mpr hi.symm),Complex.ofReal_div,Complex.ofReal_one]
  field_simp

include hχ h in
theorem coherence (i j : K × K) (hi : i ≠ j) :
    transition (chirp χ i) (chirp χ j) ≤ 1/n := by
  by_cases he : i.1 = j.1
  · rcases i with ⟨a,x⟩
    rcases j with ⟨b,y⟩
    change a = b at he
    subst b
    rw [ortho χ hχ a x y (fun h => hi (Prod.ext rfl h))]
    positivity
  exact (distinct χ hχ h i j he).le

#print axioms gauss
#print axioms distinct
#print axioms coherence
end
end GrowthMub
