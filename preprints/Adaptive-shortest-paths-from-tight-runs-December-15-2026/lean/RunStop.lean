import RunKey
namespace CycleSSSP.Runs
open Prediction
noncomputable section
variable {V : Type} {r : V → ℕ} {E : Graph V} {P D : Labels V} {x y z : V}
    {s t u : ℝ}

/-- It is safe to omit the expensive last outgoing row when testing the
proposal. Removing its record at the tail cannot hide an earlier gap. -/
theorem omit_last (pos : Forward r E) (single : ∀ a c q, D a c → D a q → c = q)
    (last : D y s) (early : Earlier r x t y s) :
    Offer E P D x t ↔ Offer E P (fun a c => D a c ∧ a ≠ y) x t := by
  constructor
  · rintro (p|⟨a,c,w,f,e,rfl⟩)
    · exact Or.inl p
    refine Or.inr ⟨_,_,_,⟨f,?_⟩,e,rfl⟩
    rintro rfl
    have eq := single _ _ _ f last
    subst c
    have h := trans (pos _ _ _ e s) early
    rcases h with l|⟨_,l⟩ <;> exact (lt_irrefl _ l).elim
  · rintro (p|⟨a,c,w,f,e,rfl⟩)
    · exact Or.inl p
    · exact Or.inr ⟨a,c,w,f.1,e,rfl⟩

/-- If there is no gap strictly earlier than the last key, the last
attained cost is optimal too. -/
theorem include_last (pos : Forward r E) (safe : Safe r E P D y s)
    (real : Walk E P y s) (last : D y s)
    (single : ∀ a c q, D a c → D a q → c = q) : Least (Walk E P) y s := by
  refine ⟨real,?_⟩
  intro t w
  by_contra! h
  obtain ⟨u,d,b⟩ := prefix_bound pos safe w (Or.inl h)
  exact h.not_ge ((single _ _ _ last d).le.trans b)

def Tight (E : Graph V) (x : V) (t : ℝ) (y : V) (s : ℝ) :=
  ∃ w, E x y w ∧ s = t+w

/-- The greedy candidate at z was chosen from the vertices not yet
accepted at x. The competing gap y beats it, so there is no tight
edge into the gap from the last accepted vertex. -/
theorem cut_break (gap : Earlier r y s z u)
    (greedy : ∀ w, E x y w → ¬ Earlier r y (t+w) z u) :
    ¬ Tight E x t y s := by
  rintro ⟨w,e,rfl⟩
  exact greedy w e gap

/-- The first gap and every preceding label have the asserted true
cost on a semantic run that discarded a nonempty suffix. -/
theorem interrupted (pos : Forward r E) (safe : Safe r E P D y s)
    (real : ∀ a c, D a c → Walk E P a c)
    (single : ∀ a c q, D a c → D a q → c = q)
    (miss : Gap E P D y s) (record : D x t) (ok : Earlier r x t y s)
    (next : Earlier r y s z u)
    (greedy : ∀ w, E x y w → ¬ Earlier r y (t+w) z u) :
    Least (Walk E P) x t ∧ Least (Walk E P) y s ∧ ¬ Tight E x t y s := by
  exact ⟨(prefix_iff pos safe real single ok).mp record,
    first_gap pos safe real miss, cut_break next greedy⟩

#print axioms omit_last
#print axioms include_last
#print axioms cut_break
#print axioms interrupted
end
end CycleSSSP.Runs
