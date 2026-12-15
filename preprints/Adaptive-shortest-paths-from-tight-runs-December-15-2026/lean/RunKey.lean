import PredictBase

/- Vertices are ordered by distance and then by a topological rank of
the zero arcs after zero-component contraction. -/
namespace CycleSSSP.Runs
open Prediction
noncomputable section
variable {V : Type} (r : V → ℕ)

def Earlier (x : V) (t : ℝ) (y : V) (s : ℝ) :=
  t < s ∨ t = s ∧ r x < r y

def Forward (E : Graph V) :=
  ∀ x y w, E x y w → ∀ t, Earlier r x t y (t+w)

variable {r} {x y z : V} {s t u : ℝ} {D P : Labels V} {E : Graph V}

theorem trans (p : Earlier r x t y s) (q : Earlier r y s z u) :
    Earlier r x t z u := by
  rcases p with h|⟨h,i⟩ <;> rcases q with g|⟨g,j⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h.trans g,i.trans j⟩

theorem lower (h : t ≤ s) (p : Earlier r x s y u) :
    Earlier r x t y u := by
  rcases lt_or_eq_of_le h with l|e
  · exact Or.inl (l.trans_le (p.elim LT.lt.le (fun q => q.1.le)))
  · exact e.symm ▸ p

theorem forward (nn : Nonneg E) (rank : ∀ a b, E a b 0 → r a < r b) :
    Forward r E := by
  intro a b w e c
  rcases (nn _ _ _ e).eq_or_lt with h|h
  · subst w
    exact Or.inr ⟨by linarith,rank _ _ e⟩
  · exact Or.inl (by linarith)

def Safe (r : V → ℕ) (E : Graph V) (P D : Labels V) (y : V) (s : ℝ) :=
  ∀ x t, Earlier r x t y s → ¬ Gap E P D x t

theorem prefix_bound (pos : Forward r E) (safe : Safe r E P D y s)
    (w : Walk E P x t) (lt : Earlier r x t y s) : Beats D x t := by
  induction w with
  | start a => exact beats_offer (Or.inl a) (safe _ _ lt)
  | @step a b c d _ e ih =>
    obtain ⟨q,h,l⟩ := ih (trans (pos _ _ _ e c) lt)
    obtain ⟨u,f,j⟩ := beats_offer (Or.inr ⟨a,q,d,h,e,rfl⟩)
      (safe _ _ (lower (show q+d ≤ c+d by linarith) lt))
    exact ⟨u,f,by linarith⟩

theorem first_gap (pos : Forward r E) (safe : Safe r E P D y s)
    (real : ∀ x t, D x t → Walk E P x t)
    (g : Gap E P D y s) : Least (Walk E P) y s := by
  constructor
  · rcases g.1 with h|⟨a,q,d,f,e,rfl⟩
    · exact .start h
    · exact .step (real _ _ f) e
  · intro t w
    by_contra! h
    obtain ⟨u,f,j⟩ := prefix_bound pos safe w (Or.inl h)
    exact g.2 ⟨u,f,j.trans h.le⟩

/-- All records strictly before the first gap, and only those, give
the corresponding initial segment of the true distance order. -/
theorem prefix_iff (pos : Forward r E) (safe : Safe r E P D y s)
    (real : ∀ a c, D a c → Walk E P a c)
    (single : ∀ a c u, D a c → D a u → c = u)
    (lt : Earlier r x t y s) :
    D x t ↔ Least (Walk E P) x t := by
  constructor
  · intro d
    refine ⟨real _ _ d,?_⟩
    intro q w
    by_contra! h
    obtain ⟨u,f,j⟩ := prefix_bound pos safe w (lower h.le lt)
    exact h.not_ge ((single _ _ _ d f).le.trans j)
  · intro opt
    obtain ⟨u,f,j⟩ := prefix_bound pos safe opt.1 lt
    exact (le_antisymm j (opt.2 _ (real _ _ f))) ▸ f

#print axioms trans
#print axioms lower
#print axioms forward
#print axioms prefix_bound
#print axioms first_gap
#print axioms prefix_iff
end
end CycleSSSP.Runs
