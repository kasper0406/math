import CycleBase

namespace CycleSSSP.Selective
noncomputable section
variable {V : Type} (E : Graph V) (a f : V → ℝ) (S : V → Prop)

/-- The frozen increasing DAG, with old costs as starts. -/
structure Pass : Prop where
  high : ∀ x, f x ≤ a x
  edge : ∀ x y w, E x y w → a x < a y → f y ≤ f x+w
  parent : ∀ y, f y < a y → ∃ x w, E x y w ∧ a x < a y ∧ f x+w = f y

structure Local : Prop where
  high : ∀ x, f x ≤ a x
  fixed : ∀ x, ¬ S x → f x = a x
  heads : ∀ x y w, E x y w → a x+w < a y → S y ∧ f y ≤ a x+w
  close : ∀ x y w, E x y w → S x → a x < a y → S y
  internal : ∀ x y w, E x y w → S x → S y → a x < a y → f y ≤ f x+w
  attained : ∀ y, f y < a y → ∃ x w, E x y w ∧ a x < a y ∧
    ((S x ∧ f x+w = f y) ∨ (a x+w = f y))

variable {E a f S} {g : V → ℝ}

theorem extendPass (p : Local E a f S) : Pass E a f := by
  have cap : ∀ x y w, E x y w → a x < a y → f y ≤ f x+w := by
    intro x y w e h
    by_cases v : S x
    · exact p.internal _ _ _ e v (p.close _ _ _ e v h) h
    rw [p.fixed _ v]
    rcases lt_or_ge (a x+w) (a y) with l | l
    · exact (p.heads _ _ _ e l).2
    exact (p.high y).trans l
  refine ⟨p.high,cap,?_⟩
  intro y l
  obtain ⟨x,w,e,h,r⟩ := p.attained y l
  refine ⟨x,w,e,h,?_⟩
  rcases r with r|r
  · exact r.2
  exact le_antisymm (by linarith [p.high x]) (cap x y w e h)

theorem next (p : Local E a f S) {x y w} (e : E x y w) (h : f x+w < f y) :
    S x ∧ f x < a x := by
  have l : f x < a x := by
    by_contra! r
    have old : a x+w < a y := by linarith [p.high y]
    linarith [(p.heads _ _ _ e old).2]
  exact ⟨Classical.byContradiction (fun no => l.ne (p.fixed _ no)),l⟩

theorem same (p : Pass E a f) (q : Pass E a g) (rank : V → ℕ)
    (earlier : ∀ x y, a x < a y → rank x < rank y) : f = g := by
  suffices ∀ k : ℕ, ∀ y, rank y = k → f y = g y from funext fun y => this _ y rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y ky
    rcases lt_trichotomy (f y) (g y) with l|l|l
    · obtain ⟨x,w,e,t,v⟩ := p.parent y (l.trans_le (q.high y))
      rw [ih _ ((earlier _ _ t).trans_eq ky) x rfl] at v
      linarith [q.edge _ _ _ e t]
    · exact l
    · obtain ⟨x,w,e,t,v⟩ := q.parent y (l.trans_le (p.high y))
      rw [← ih _ ((earlier _ _ t).trans_eq ky) x rfl] at v
      linarith [p.edge _ _ _ e t]

#print axioms extendPass
#print axioms next
#print axioms same
end
end CycleSSSP.Selective
