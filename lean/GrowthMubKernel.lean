import GrowthMubLine

/-! The two frequency coordinates separate every ordered pair of
distinct inputs. All diagonal pairs have frequency zero. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

variable (h : (2:K) ≠ 0)

include hχ in
theorem orthogonal (e f : K × K) :
    ∑ t, phase χ t e * star (phase χ t f) =
      if freq e = freq f then (n:ℂ)^2 else 0 := by
  have he (a b : K) :
      phase χ (a,b) e * star (phase χ (a,b) f) =
        χ (a*((freq e).1-(freq f).1)) * χ (b*((freq e).2-(freq f).2)) := by
    rw [phase,phase,diff,← AddChar.map_add_eq_mul]
    congr 1
    dsimp
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [he,← Finset.mul_sum,← Finset.sum_mul,AddChar.sum_mulShift _ hχ]
  by_cases h1 : (freq e).1 = (freq f).1 <;> by_cases h2 : (freq e).2 = (freq f).2
  · rw [ite_eq_left (Prod.ext h1 h2)]
    simp [h1,h2,pow_two]
  · have hh : freq e ≠ freq f := fun hh => h2 (congrArg Prod.snd hh)
    simp [hh,sub_ne_zero.mpr h2]
  · have hh : freq e ≠ freq f := fun hh => h1 (congrArg Prod.fst hh)
    simp [hh,sub_ne_zero.mpr h1]
  · have hh : freq e ≠ freq f := fun hh => h1 (congrArg Prod.fst hh)
    simp [hh,sub_ne_zero.mpr h1]

omit [Fintype K] [DecidableEq K] in
include h in
theorem injective_off (e f : K × K) (he : e.1 ≠ e.2) (hf : freq e = freq f) : e = f := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj hf
  have hh : e.1 + e.2 = f.1 + f.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    calc
      _ = e.1^2-e.2^2 := by ring
      _ = f.1^2-f.2^2 := h1
      _ = (e.1-e.2) * (f.1+f.2) := by rw [h2]; ring
  refine Prod.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)
  · linear_combination hh + h2
  linear_combination hh - h2

include hχ in
theorem energy (u : K → ℂ) :
    ((∑ t, transition u (chirp χ t)^2:ℝ):ℂ) =
    ∑ e, ∑ f, if freq e = freq f then weight u e * star (weight u f) else 0 := by
  have hn : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (card_pos (K:=K)).ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  have he (t : K × K) :
      ((transition u (chirp χ t)^2:ℝ):ℂ) * (n:ℂ)^2 =
        score χ u t * star (score χ u t) := by
    rw [← expand,Complex.ofReal_pow,star_mul,show star (n:ℂ) = (n:ℂ) by simp,
      show star (transition u (chirp χ t):ℂ) = transition u (chirp χ t) by simp]
    ring
  rw [Complex.ofReal_sum,sum_mul]
  simp_rw [he,score,star_sum,Finset.sum_mul,Finset.mul_sum,star_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [show ∀ t, weight u e * phase χ t e * (star (phase χ t f) * star (weight u f)) =
      weight u e * star (weight u f) * (phase χ t e * star (phase χ t f)) by intro t; ring]
  rw [← Finset.mul_sum,orthogonal χ hχ]
  split <;> simp

#print axioms energy
#print axioms injective_off
end
end GrowthMub
