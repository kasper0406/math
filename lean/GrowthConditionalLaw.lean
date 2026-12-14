import GrowthConditionalPrice
import GrowthConditionalLift

/-! Conditional laws of exact multiplication. The two laws can differ. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
variable (A B C : τ → Matrix ι ι ℂ)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))

local notation "G" => (∑ t, g t)

def Single (q : τ × ι → ℝ) :=
  Joint (oneX A C) (fun _ => oneY B) (first A B C) (last A B C) g (n^3) q
def Pair (q : τ × ι × ι → ℝ) :=
  Joint (twoX A) (twoY B C) (corners A B C) (edge A B C) g (n^3) q

include hid in
theorem single (hn : 0 < n) : ∃ q, Single A B C q := by
  refine lift _ _ _ _ _ _ (one_wire A B C hid) (by positivity)
    (by rw [Fintype.card_prod,Nat.cast_mul]; ring) ?_ ?_
    (fun t => (totals A B C t).1) (fun t => (totals A B C t).2.1)
    (fun t i => (prices A B C t i (i,i)).1)
  · intro a
    unfold first growth rowLaw leftMass
    positivity
  intro a
  unfold last growth colLaw rightMass
  positivity

include hid in
theorem pair (hn : 0 < n) : ∃ q, Pair A B C q := by
  refine lift _ _ _ _ _ _ (two_wires A B C hid) (by positivity)
    (by rw [Fintype.card_prod,Nat.cast_mul]; ring) ?_ ?_
    (fun t => (totals A B C t).2.2.1) (fun t => (totals A B C t).2.2.2)
    (fun t i => (prices A B C t i.1 i).2)
  · intro a
    unfold corners GrowthRecord.product growth rowLaw colLaw leftMass rightMass
    positivity
  intro a
  unfold edge growth
  positivity

open GrowthRecord

def labelGap (p : τ → ℝ) :=
  log G - entropy p - ∑ t, p t * log (g t)

theorem info {q} (hq : Pair A B C q) :
    0 ≤ dependence q ∧ 0 ≤ labelGap A B C (mass q) ∧ 0 ≤ gap q g (edge A B C) ∧
    dependence q + labelGap A B C (mass q) + gap q g (edge A B C) ≤
      2 * (log G - log (n^3)) := by
  have hh := hq.1
  have hp := hh.total
  have hn := hh.nonnegative
  have hg (t) : 0 ≤ g t := by unfold growth; positivity
  have hu := information q hp hn (rowLaw A) (colLaw B)
    (fun t => (sizes A t).1) (fun t => (sizes B t).2.1)
    (fun t => (sizes A t).2.2.1) (fun t => (sizes B t).2.2.2) _ hg
    (fun a h => (support hh a h).1)
  have he := upper (GrowthRecord.total q hp) (GrowthRecord.nonneg q hn) hg
    (fun t h => (mul_pos hh.positive h).trans_le (charges hh t))
  have hs := paired hh
  exact ⟨positive q hp hn,by unfold labelGap; linarith only [he],hs.2.1,
    (add_le_add_left hu _).trans hs.2.2⟩

include hid in
theorem consequence (hn : 0 < n) :
    ∃ q, Pair A B C q ∧
      (∀ t, n^3 * mass q t ≤ g t) ∧
      3 * log n - log (Fintype.card τ) ≤ entropy q - entropy (mass q) ∧
      dependence q ≤ 2 * (log G - 3 * log n) := by
  obtain ⟨q,hq⟩ := pair A B C hid hn
  obtain ⟨_,hl,he,h⟩ := info A B C hq
  have hu := (uncertainty hq.1).1
  rw [log_pow,Nat.cast_ofNat] at h hu
  exact ⟨q,hq,charges hq.1,hu,by linarith⟩

#print axioms single
#print axioms pair
#print axioms info
#print axioms consequence
end
end GrowthConditional
