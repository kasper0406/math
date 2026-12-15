import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace GateMass

/-- Two positions at the same aligned depth sharing one descendant are equal.
Intervals at different aligned depths are disjoint. -/
theorem disjoint {V : Type} (depth : V → ℕ) (up : V → ℕ → V)
    (x y u : V) (r s w i j : ℕ) (a : depth x = r*(2*w))
    (b : depth y = s*(2*w))
    (left : depth u = depth x+i) (right : depth u = depth y+j)
    (li : i < w) (lj : j < w) (px : up u i = x) (py : up u j = y) :
    x = y ∧ i = j := by
  rcases lt_trichotomy r s with h|h|h
  · have l := Nat.mul_le_mul_right (2*w) h
    rw [Nat.succ_mul] at l
    omega
  · subst s
    have e : i = j := by omega
    subst j
    exact ⟨px.symm.trans py,rfl⟩
  · have l := Nat.mul_le_mul_right (2*w) h
    rw [Nat.succ_mul] at l
    omega

theorem pack {k b w : ℕ} (f : Fin b × Fin w → Fin k) (p : Function.Injective f) :
    b*w ≤ k := by simpa using Fintype.card_le_of_injective f p

/-- Starting with witness width w, a collection of levels fitting
in the k changed vertices. -/
inductive Levels (k : ℕ) : ℕ → ℕ → Prop
  | nil (w : ℕ) : Levels k w 0
  | cons {w count more} : count*w ≤ k → Levels k (2*w) more →
      Levels k w (count+more)

theorem tail {k w n : ℕ} (p : Levels k w n) : n*w ≤ 2*k := by
  induction p with
  | nil => simp
  | @cons w count more a _ ih =>
    rw [show more*(2*w) = 2*(more*w) by ac_rfl] at ih
    rw [Nat.add_mul]
    omega

theorem total {k n : ℕ} (p : Levels k 1 n) : k+n ≤ 3*k := by
  have := tail p
  omega

theorem twice {k a b t u : ℕ} (x : Levels a 1 t) (y : Levels b 1 u)
    (p : a ≤ k) (q : b ≤ k) : a+t+(b+u) ≤ 6*k := by
  have := total x
  have := total y
  omega

#print axioms disjoint
#print axioms pack
#print axioms tail
#print axioms total
#print axioms twice
end GateMass
