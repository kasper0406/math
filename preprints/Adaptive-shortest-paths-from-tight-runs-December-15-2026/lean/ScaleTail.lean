import Mathlib.Order.Fin.Basic
import ScaleReach

namespace CycleSSSP.Kernel

variable {V I : Type} {F : Arcs V} {s t : I → V} {x y : V}

def Queries (s t : I → V) : Arcs V := fun x y => ∃ i, s i = x ∧ t i = y
def Reach (F : Arcs V) (x y : V) := x = y ∨ Route F x y
def Transition (F : Arcs V) (s t : I → V) : Arcs I :=
  fun i j => Reach F (t i) (s j)

theorem realize {i j : I} (p : Route (Transition F s t) i j) :
    Route (Join F (Queries s t)) (s i) (s j) := by
  have one {a b : I} (h : Transition F s t a b) :
      Route (Join F (Queries s t)) (s a) (s b) := by
    have q : Queries s t (s a) (t a) := ⟨a,rfl,rfl⟩
    rcases h with e|r
    · rw [e] at q
      exact .one (Or.inr q)
    · exact .cons (Or.inr q) (left_route r)
  induction p with
  | one e => exact one e
  | cons e _ ih => exact append_route (one e) ih

theorem extract (p : Route (Join F (Queries s t)) x y) :
    ∀ i j, Reach F (t i) x → y = s j → Route (Transition F s t) i j := by
  have extend {a b d} (e : F b d) (r : Reach F a b) : Reach F a d := by
    rcases r with rfl|u
    · exact Or.inr (.one e)
    · exact Or.inr (append_route u (.one e))
  induction p with
  | one e =>
    intro i j r h
    subst h
    rcases e with f|⟨k,hk,h⟩
    · exact .one (extend f r)
    · subst hk
      exact .cons r (.one (Or.inl h))
  | cons e _ ih =>
    intro i j r h
    rcases e with f|⟨k,hk,h'⟩
    · exact ih i j (extend f r) h
    · subst hk
      exact .cons r (ih k j (Or.inl h') h)

/-- Only reachability from query heads to query tails matters.
Use the subtype of any chosen query subset for I. -/
theorem transition_test (ac : Acyclic F) :
    Acyclic (Join F (Queries s t)) ↔ Acyclic (Transition F s t) := by
  constructor
  · intro h i p
    exact h _ (realize p)
  · intro h x p
    rcases split p with f|⟨a,b,r,⟨i,rfl,rfl⟩,q⟩
    · exact ac _ f
    apply h i
    rcases q with rfl|g
    · exact .one r
    · rcases r with rfl|u
      · exact extract g i i (Or.inl rfl) rfl
      · exact extract (append_route g (left_route u)) i i (Or.inl rfl) rfl

theorem projected_test {W : Type} {G : Arcs W} {a b : I → W}
    (fa : Acyclic F) (ga : Acyclic G)
    (same : ∀ i j, Reach F (t i) (s j) ↔ Reach G (b i) (a j)) :
    Acyclic (Join F (Queries s t)) ↔ Acyclic (Join G (Queries a b)) := by
  rw [transition_test fa, transition_test ga]
  have e : Transition F s t = Transition G a b :=
    funext fun i => funext fun j => propext (same i j)
  rw [e]

/-- On a chain the first reachable vertex represents exactly the suffix. -/
theorem suffix_test {k : ℕ} {chain : Fin k → V} {i j : Fin k}
    (ordered : ∀ p q, p < q → Route F (chain p) (chain q))
    (seen : Reach F x (chain i)) (first : ∀ p, Reach F x (chain p) → i ≤ p) :
    Reach F x (chain j) ↔ i ≤ j := by
  refine ⟨first j,fun le => ?_⟩
  rcases le.eq_or_lt with e|h
  · exact e ▸ seen
  rcases seen with rfl|u
  · exact Or.inr (ordered _ _ h)
  · exact Or.inr (append_route u (ordered _ _ h))

#print axioms realize
#print axioms extract
#print axioms transition_test
#print axioms projected_test
#print axioms suffix_test
end CycleSSSP.Kernel
