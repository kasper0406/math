import MergePlan

namespace CycleSSSP.Growth
open CycleSSSP.Merge
noncomputable section
variable {V : Type} (E : Graph V) (d A f : V → ℝ) (o : V → V) (P : V → Prop)

/-- Roots retain their original price. Every other vertex has a supporting
parent in the same component. Only listed components can violate a root. -/
structure Forest : Prop where
  low : ∀ x, d x ≤ f x
  high : ∀ x, f x ≤ A x
  fixed : ∀ x, o x = x → f x = A x
  supported : ∀ x, o x ≠ x → f x < A x ∧
    ∃ z b, E z x b ∧ o z = o x ∧ f z+b = f x
  quiet : ∀ x y w, E x y w → o y = y → ¬ P (o x) → A y ≤ f x+w

/-- p is the provisional price used during exploration. An old listed
component starts at its original root price even if it is itself claimed.
q maps a vertex to the listed origin of its exploration (itself at roots
untouched by this round). -/
structure Epoch (g p : V → ℝ) (u q : V → V) (Q : V → Prop) : Prop where
  valid : ∀ x, d x ≤ g x
  decrease : ∀ x, g x ≤ f x
  keep : ∀ x, u x = x → o x = x ∧ g x = f x
  shift : ∀ x z, o z = o x → u z = u x ∧ g z + f x = f z + g x
  linked : ∀ x, o x = x → u x ≠ x → g x < A x ∧
    ∃ z b, E z x b ∧ u z = u x ∧ g z+b = g x
  processed : ∀ x y w, E x y w → u y = y →
    (A y ≤ p x+w) ∨ (¬ P (o x) ∧ p x = f x)
  owed : ∀ x, g x < p x → P (u x) ∧ P (q x) ∧ q x ≠ u x ∧ u (q x) = u x
  listed : ∀ x y w, E x y w → u y = y → g x+w < A y →
    (P (u x) ∧ P (q x) ∧ q x ≠ u x ∧ u (q x) = u x) → Q (u x)

variable {E d A f o P} {g p : V → ℝ} {u q : V → V} {Q : V → Prop}

theorem init (le : ∀ x, d x ≤ A x) : Forest E d A A id (fun _ => True) :=
  ⟨le,fun _ => le_rfl,fun _ _ => rfl,fun _ h => False.elim (h rfl),
    fun _ _ _ _ _ h => False.elim (h trivial)⟩

theorem progress (s : Forest E d A f o P) (t : Epoch E d A f o P g p u q Q) :
    Forest E d A g u Q := by
  refine ⟨t.valid,fun x => (t.decrease x).trans (s.high x),?_,?_,?_⟩
  · intro x l
    exact (t.keep x l).2.trans (s.fixed x (t.keep x l).1)
  · intro x l
    by_cases h : o x = x
    · exact t.linked x h l
    obtain ⟨lo,z,b,e,a,c⟩ := s.supported x h
    obtain ⟨m,r⟩ := t.shift x z a
    exact ⟨(t.decrease _).trans_lt lo,z,b,e,m,by linarith⟩
  · intro x y w e h quiet
    by_contra! v
    have j : A y ≤ p x + w := by
      rcases t.processed _ _ _ e h with a|⟨a,r⟩
      · exact a
      rw [r]
      exact s.quiet x y w e (t.keep y h).1 a
    exact quiet (t.listed _ _ _ e h v (t.owed x (by linarith)))

theorem done (s : Forest E d A f o (fun _ => False)) : Trial E d A f := by
  refine ⟨s.low,s.high,?_⟩
  intro x y w e l
  have n : o y ≠ y := by
    intro h
    exact l.not_ge ((s.high _).trans (s.quiet _ _ _ e h (by simp)))
  obtain ⟨a,z,b,k,_,m⟩ := s.supported y n
  exact ⟨z,b,k,m,a⟩

/-- At the last scan an already processed origin cannot be claimed. -/
theorem retired {a b c w : ℝ} (order : a ≤ b) (path : b ≤ c) (nonneg : 0 ≤ w) :
    ¬ c+w < a := by linarith

/-- A provisional price that falls again during consolidation has a listed
origin different from its final root. The path length h stays the same. -/
theorem delayed (s : Forest E d A f o P) {x z : V} {h : ℝ}
    (keep : ∀ y, u y = y → o y = y ∧ g y = f y)
    (same : u z = u x) (old : p x = A z+h) (new : g x = g z+h)
    (drop : g x < p x) : z ≠ u x := by
  intro e
  have r := keep z (same.trans e.symm)
  have := s.fixed z r.1
  linarith [r.2]

#print axioms init
#print axioms progress
#print axioms done
#print axioms retired
#print axioms delayed
end
end CycleSSSP.Growth
