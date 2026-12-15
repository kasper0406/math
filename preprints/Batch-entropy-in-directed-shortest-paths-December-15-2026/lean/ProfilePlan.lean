import ProfileBatch

namespace CycleSSSP.Profiles
open Strips
noncomputable section
variable {V : Type} {E : Graph V} {P D Q : Labels V} {l p q : V → ℝ}
variable {t u C b : ℝ} {r : V → ℕ}

/-- The final ceiling C can be the sum of input lengths and finite
start costs, increased to exceed all labels. -/
structure Horizon (E : Graph V) (l p : V → ℝ) (r : V → ℕ) (C : ℝ) : Prop where
  cap : ∀ v, p v ≤ C
  incoming : ∀ x y w, E x y w → r x < r y → p y ≤ p x+w
  back : ∀ x y w, E x y w → r y ≤ r x → p y ≤ l x+w
  realizes : ∀ y, p y = C ∨
    (∃ x w, E x y w ∧ r y ≤ r x ∧ p y = l x+w) ∨
    (∃ x w, E x y w ∧ r x < r y ∧ p y = p x+w)

theorem margins (h : Horizon E l p r C) (f : Feasible E l)
    (lt : ∀ x, l x < C) (strict : ∀ x y w, E x y w → r y ≤ r x → l y < l x+w)
    (y : V) : l y < p y := by
  generalize he : r y = i
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    rcases h.realizes y with z|⟨x,w,e,d,z⟩|⟨x,w,e,d,z⟩
    · exact z.symm ▸ lt y
    · linarith [strict _ _ _ e d]
    · have a := ih (r x) (by omega) x rfl
      linarith [f x y w e]

theorem make_plan (h : Horizon E l p r C) (f : Feasible E l)
    (lt : ∀ x, l x < C) (strict : ∀ x y w, E x y w → r y ≤ r x → l y < l x+w) :
    Plan E l p r := by
  have wide := margins h f lt strict
  refine ⟨f,wide,?_,?_⟩
  · intro x y w e
    rcases lt_or_ge (r x) (r y) with a|a
    · exact h.incoming _ _ _ e a
    · linarith [wide x,h.back _ _ _ e a]
  · intro x y w e a
    by_contra! d
    linarith [h.back _ _ _ e d]

theorem maximal (h : Horizon E l p r C) (other : Plan E l q r) (cap : ∀ y, q y ≤ C)
    (y : V) : q y ≤ p y := by
  generalize he : r y = i
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    rcases h.realizes y with z|⟨x,w,e,d,z⟩|⟨x,w,e,d,z⟩
    · linarith [cap y]
    · by_contra! failure
      have := other.order _ _ _ e (by linarith)
      omega
    · have a := ih (r x) (by omega) x rfl
      linarith [other.slope _ _ _ e]

theorem uniform (f : Feasible E l) (pos : 0 < b)
    (order : ∀ x y w, E x y w → l x+w < l y+b → r x < r y) :
    Plan E l (fun x => l x+b) r := by
  refine ⟨f,fun x => by linarith,?_,order⟩
  intro x y w e
  linarith [f _ _ _ e]

/-- Every new possible pivot is separated from the last pivot by at
least the width of the previous profile at the new pivot vertex. -/
theorem separation (s : Safe E P D) (plan : Plan E l p r) (pivot : Pivot E P D l t)
    (pass : Batch E P D Q p r t) (next : Pivot E P (fun x z => D x z ∨ Q x z) l u)
    (width : ∀ x, l x+b ≤ p x) : t+b ≤ u := by
  obtain ⟨x,free,o⟩ := next.attains
  have both : Safe E P (fun x z => D x z ∨ Q x z) := by
    rintro y z (m|m)
    · exact s _ _ m
    · exact ((exact_batch s plan pivot pass).mp m).2.1
  have w := offered both o
  have f : Free D x := by
    rintro ⟨z,m⟩
    exact free ⟨_,Or.inl m⟩
  by_contra! fail
  obtain ⟨z,m,_⟩ := coverage s plan pivot pass w f (by linarith [width x])
  exact free ⟨_,Or.inr m⟩

/-- A set of errors of spread strictly smaller than b can meet at most
two greedy uniform batches. -/
theorem no_three {v x z : ℝ} (a : t+b ≤ u) (d : u+b ≤ v)
    (first : x < t+b) (last : v ≤ z) (close : z ≤ x+b) : False := by
  linarith

#print axioms margins
#print axioms make_plan
#print axioms maximal
#print axioms uniform
#print axioms separation
#print axioms no_three
end
end CycleSSSP.Profiles
