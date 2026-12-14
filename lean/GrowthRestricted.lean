import GrowthTurnEfficient
import GrowthMixedTrace

/-! Polynomial versions of the two restricted penalties, and an
explicit alternative under joint near-optimality. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]

variable (A B C : τ → Matrix ι ι 𝕜)
local notation "n" => (Fintype.card ι : ℝ)
local notation "R" => (Fintype.card τ : ℝ)
local notation "γ" => (∑ t, weights A B C t)

private theorem fourth (x g r L : ℝ) (hx : 0 < x)
    (h : x^9 ≤ g^2*r) (hr : r^4 ≤ L*x^9) : x^27 ≤ L*g^8 := by
  apply le_of_mul_le_mul_left _ (pow_pos hx 9)
  have he := pow_le_pow_left₀ (by positivity) h 4
  linarith only [he,mul_le_mul_of_nonneg_left hr (show 0 ≤ g^8 by positivity)]

theorem saturated_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ t, (A t).rank = Fintype.card ι ^ 3) (hn : 0 < n)
    (L : ℝ) (hr : R^4 ≤ L*n^9) : n^27 ≤ L*γ^8 :=
  fourth _ _ _ _ hn (saturated A B C hid he) hr

theorem signed_budget [DecidableEq τ] (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hh : ∀ t, (cycle A B C t)ᴴ = cycle A B C t)
    (hc : ∀ s t, s ≠ t → 0 ≤ crossing A B C s t)
    (hn : 0 < n) (L : ℝ) (hr : R^4 ≤ L*n^9) : n^27 ≤ L*γ^8 :=
  fourth _ _ _ _ hn (signed_penalty A B C hid hh hc) hr

theorem surplus_alternative {b ε : ℝ} (h : GrowthRepair.Efficient b ε A B C) :
    n^9 ≤ 8*γ^2*R ∨
    n^6 ≤ (((∑ t, (A t).rank : ℕ) : ℝ) - n^3) * (2*(n*(1+b)+ε)*γ) := by
  obtain ⟨S,hS,hc,hd⟩ := efficient_surplus A B C h
  by_cases hs : n^3 ≤ 2*S
  · left
    linarith only [pow_le_pow_left₀ (by positivity) hs 3,hc]
  right
  let m := ((∑ t, (A t).rank : ℕ) : ℝ)
  have hm : n^3 ≤ m := by unfold m; exact_mod_cast count A B C h.1
  have ha : n^3 ≤ 2*(n^3-S) := by linarith only [hs]
  have hb : n^3 ≤ 2*(m-S) := by linarith only [hs,hm]
  have hh := mul_le_mul ha hb (by positivity) (by linarith only [ha,show 0 ≤ n^3 by positivity])
  have he := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ n^3 by positivity)
  unfold m at he hh
  linarith only [hh,he,hd]

end
end GrowthTurn
