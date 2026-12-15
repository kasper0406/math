import ClockPlace
import Mathlib.Data.Finset.Card

namespace AlarmSSSP
open Finset
open scoped Classical

variable {V : Type} {E : V → V → ℝ → Prop}

/-- At x group incident arcs by their original head, in either orientation. -/
def Incident (E : V → V → ℝ → Prop) (x h : V) (w : ℝ) :=
  E x h w ∨ (x = h ∧ ∃ u, E u h w)

def Regular (E : V → V → ℝ → Prop) (B : Finset V) (factor : ℝ) :=
  ∀ x h k w z, Incident E x h w → Incident E x k z →
    h ∉ B → k ∉ B → 0 < w ∧ z ≤ factor*w

def Conflict (E : V → V → ℝ → Prop) (f : Finset V) :=
  ∃ x h k w z, h ∈ f ∧ k ∈ f ∧ Incident E x h w ∧ Incident E x k z ∧
    (w ≤ 0 ∨ 2*w < z)

theorem hit {B f : Finset V} (ok : Regular E B 2) (bad : Conflict E f) :
    ∃ h ∈ f, h ∈ B := by
  obtain ⟨x,h,k,w,z,hf,kf,hx,kx,e⟩ := bad
  by_cases a : h ∈ B
  · exact ⟨h,hf,a⟩
  by_cases b : k ∈ B
  · exact ⟨k,kf,b⟩
  have g := ok _ _ _ _ _ hx kx a b
  exact False.elim (e.elim g.1.not_ge g.2.not_gt)

theorem twice_opt {B : Finset V} {s : Finset (Finset V)} (ok : Regular E B 2)
    (pair : ∀ f ∈ s, Conflict E f ∧ f.card ≤ 2)
    (disjoint : ∀ f ∈ s, ∀ g ∈ s, ∀ h ∈ f, h ∈ g → f = g) :
    (s.biUnion id).card ≤ 2 * B.card := by
  have picks (f : s) : ∃ h ∈ f.val, h ∈ B := hit ok (pair f f.property).1
  choose p mem belongs using picks
  have bound : s.card ≤ B.card := by
    let chooseB (f : s) : B := ⟨p f,belongs f⟩
    have inj : Function.Injective chooseB := by
      intro f g h
      have eq : p f = p g := congrArg Subtype.val h
      exact Subtype.ext (disjoint f f.property g g.property _ (mem f) (eq.symm ▸ mem g))
    simpa using Fintype.card_le_of_injective _ inj
  apply card_biUnion_le.trans
  have z := sum_le_sum (s := s) (fun f mf => (pair f mf).2)
  rw [sum_const,smul_eq_mul] at z
  exact z.trans (by omega)

/-- There are enough central partners after pairing opposite extremes.
A tied median is eligible at either end. Only one side can still need it. -/
theorem partners (below above upper lower n : ℕ)
    (left : 2*below ≤ n) (right : 2*above ≤ n)
    (high : n ≤ 2*(above+upper)) (low : n ≤ 2*(below+lower)) :
    below - min below above ≤ upper ∧ above - min below above ≤ lower ∧
    (below = min below above ∨ above = min below above) := by omega

theorem median_pair (x y m : ℝ)
    (far : (2*x < m ∧ m ≤ y) ∨ (x ≤ m ∧ 2*m < y)) :
    2*x < y := by rcases far with ⟨a,b⟩|⟨a,b⟩ <;> linarith

/-- Within every surviving group all weights are between its minimum
and twice the minimum. Surviving minima are in [m/2,2m]. -/
theorem survivors {P : Finset V} (mid : V → ℝ)
    (band : ∀ x h w, Incident E x h w → h ∉ P →
      ∃ a : ℝ, 0 < a ∧ a ≤ w ∧ w ≤ 2*a ∧ mid x ≤ 2*a ∧ a ≤ 2*mid x) :
    Regular E P 8 := by
  intro x h k w z wh zk goodH goodK
  obtain ⟨a,pa,al,_,ma,_⟩ := band _ _ _ wh goodH
  obtain ⟨b,_,_,bh,_,bm⟩ := band _ _ _ zk goodK
  exact ⟨pa.trans_le al,by linarith⟩

#print axioms hit
#print axioms twice_opt
#print axioms partners
#print axioms median_pair
#print axioms survivors
end AlarmSSSP
