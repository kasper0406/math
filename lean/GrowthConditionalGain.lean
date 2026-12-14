import GrowthConditionalTest
import GrowthConditionalLaw

/-! Charge conditional dependence, output mismatch and filter gains together. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ Ω κ : Type} [Fintype τ] [Fintype Ω] [Fintype κ] [DecidableEq κ]
  (x y : Ω → τ → Matrix κ Unit ℂ) (u v : τ × Ω → ℝ)
  (g : τ → ℝ) (N : ℝ)
local notation "m" => (Fintype.card Ω : ℝ)
local notation "d" => (Fintype.card κ : ℝ)


variable (q : τ × Ω → ℝ)
  (L M : Ω → Matrix κ κ ℂ)
  (hl : ∀ i, ‖(L i).det‖ = 1) (hm : ∀ i, ‖(M i).det‖ = 1)


def gain (a : τ × Ω) :=
  log (‖x a.2 a.1‖ * ‖y a.2 a.1‖) - log (price x y L M a)

include hl hm in
theorem trade (hj : Joint x y u v g N q) (he : N = d*m)
    (hc : ∀ t i, (‖x i t‖ * ‖y i t‖)^2 = u (t,i) * v (t,i)) :
    GrowthRecord.gap q g u + GrowthRecord.gap q g v +
      2 * ∑ a, q a * gain x y L M a ≤
        2 * (log (∑ t,g t) - log (N/GrowthSlice.constant)) := by
  have hh (a) : 2 * (q a * gain x y L M a) = q a * log (u a) + q a * log (v a) -
      2 * (q a * log (price x y L M a)) := by
    rcases (hj.1.nonnegative a).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨hu,hv⟩ := GrowthRecord.support hj.1 a h
    have hg := congrArg log (hc a.1 a.2)
    rw [log_pow,log_mul hu.ne' hv.ne',Nat.cast_ofNat] at hg
    unfold gain
    linarith only [congrArg (fun r : ℝ => q a * r) hg]
  have hs := sum_congr (s₁:=univ) rfl (fun a _ => hh a)
  rw [← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hs
  unfold GrowthRecord.gap
  linarith only [hs,(test _ _ _ _ _ _ _ _ _ hl hm hj he).2]


variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
variable (A B C : τ → Matrix ι ι ℂ)

local notation "g" => (fun t => growth (A t) (B t) (C t))

open GrowthRecord

theorem cost_bound {r : τ × ι × ι → ℝ} (h : Pair A B C r)
    (D E : ι × ι → Matrix ι ι ℂ)
    (hD : ∀ i, ‖(D i).det‖ = 1) (hE : ∀ i, ‖(E i).det‖ = 1) :
    dependence r + labelGap A B C (mass r) + gap r g (edge A B C) +
      2 * ∑ a, r a * gain (twoX A) (twoY B C) D E a ≤
        2 * (log (∑ t,g t) - log (n^3/GrowthSlice.constant)) := by
  have hu := information r h.1.total h.1.nonnegative (rowLaw A) (colLaw B)
    (fun t => (sizes A t).1) (fun t => (sizes B t).2.1)
    (fun t => (sizes A t).2.2.1) (fun t => (sizes B t).2.2.2) g
    (fun t => by unfold growth; positivity) (fun a ha => (support h.1 a ha).1)
  exact (add_le_add_left (add_le_add_left hu _) _).trans
    (trade _ _ _ _ _ _ _ _ _ hD hE h (by rw [Fintype.card_prod,Nat.cast_mul]; ring)
      (fun t i => (prices A B C t i.1 i).2))

#print axioms trade
#print axioms cost_bound
end
end GrowthConditional
