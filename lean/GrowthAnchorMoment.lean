import GrowthAnchorSupport

/-! A constraint on degree moments and the number of used group elements. -/
namespace GrowthAnchor
open Matrix Finset
noncomputable section

variable {H G 𝕜 : Type} [Fintype H] [Fintype G] [Field 𝕜]
local notation "n" => Fintype.card H
local notation "S" => Fintype.card G
local notation "J" => H × H × H

variable [Group G] [DecidableEq G] {T : Type} [Fintype T]
    (x y : H → H → G) {I : T → Type} [∀ t, Fintype (I t)]
    (a : T → 𝕜) (ρ : ∀ t, G →ₙ* Matrix (I t) (I t) 𝕜)
    (hr : ∀ z, (∑ t, a t * (ρ t z).trace) = if z = 1 then 1 else 0)

local notation "d" => (fun t => Fintype.card (I t))

include hr

theorem trade (hd : Decodes x y) :
    n^5 ≤ (∑ t, (d t)^2 * min ((d t)^2) n) * (active x y).card := by
  apply hd.support
  intro h
  rw [count x y 𝕜 hd h]
  exact Nat.cast_le.mpr (resolve x y a ρ hr h)

theorem moment (hd : Decodes x y) :
    n^9 ≤ ((∑ t, (d t)^3) * (active x y).card)^2 := by
  have hh : (n:ℝ)^5 ≤ (∑ t, (d t:ℝ)^2 * min ((d t:ℝ)^2) (n:ℝ)) *
      ((active x y).card:ℝ) := by exact_mod_cast trade x y a ρ hr hd
  have he (t : T) : (d t:ℝ)^2 * min ((d t:ℝ)^2) (n:ℝ) ≤
      Real.sqrt n * (d t:ℝ)^3 := by
    have hu : min ((d t:ℝ)^2) (n:ℝ) ≤ Real.sqrt n * (d t:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),sq (min _ _)]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)
  have hl := hh.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (s:=univ) (fun t _ => he t)) (by positivity))
  rw [← mul_sum,mul_assoc] at hl
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,Real.sq_sqrt (by positivity),show ((n:ℝ)^5)^2 = (n:ℝ)*(n:ℝ)^9 by ring] at hs
  by_cases hn : n = 0
  · simp [hn]
  exact_mod_cast (le_of_mul_le_mul_left hs (by positivity : 0 < (n:ℝ)))

#print axioms trade
#print axioms moment

end
end GrowthAnchor
