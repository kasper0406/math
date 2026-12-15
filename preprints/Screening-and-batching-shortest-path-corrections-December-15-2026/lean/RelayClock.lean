import CycleBase

namespace CycleSSSP.RelayClock
noncomputable section
variable {V : Type} (E : Graph V) (P : Labels V) (d : V → ℝ)

structure Solved : Prop where
  seen : ∀ x, Walk E P x (d x)
  all : ∀ x c, Walk E P x c → d x ≤ c

variable {E P d} {x : V} {z : ℝ} {F : Graph V} {f : V → ℝ}

theorem feasible (s : Solved E P d) {x y w} (e : E x y w) : d y ≤ d x+w :=
  s.all _ _ (.step (s.seen x) e)

/-- Use a different graph for the clock. It only has to dominate the
true distance differences, with an independent budget for each direction. -/
theorem envelope (s : Solved E P d) (t : Solved F P f)
    (bound : ∀ u v a, F u v a → d v ≤ d u+a) (x : V) : d x ≤ f x := by
  have covers (y c) (p : Walk F P y c) : d y ≤ c := by
    induction p with
    | start r => exact s.all _ _ (.start r)
    | step _ e ih => linarith [bound _ _ _ e]
  exact covers _ _ (t.seen x)

theorem tight_lift {R : Labels V} (s : Solved E P d)
    (keep : ∀ v c, P v c → c = d v → R v c)
    (w : Walk E P x z) (opt : z = d x) : Walk E R x z := by
  induction w with
  | start a => exact .start (keep _ _ a opt)
  | step p e ih =>
    have := s.all _ _ p
    have := feasible s e
    exact .step (ih (by linarith)) e

theorem sufficient {R : Labels V} {out : V → ℝ}
    (s : Solved E P d) (r : Solved E R out)
    (sub : ∀ v c, R v c → P v c)
    (keep : ∀ v c, P v c → c = d v → R v c) :
    out = d := by
  have incl (v c) (p : Walk E R v c) : Walk E P v c := by
    induction p with
    | start a => exact .start (sub _ _ a)
    | step _ e ih => exact .step ih e
  funext v
  exact le_antisymm (r.all _ _ (tight_lift s keep (s.seen v) rfl))
    (s.all _ _ (incl _ _ (r.seen v)))

theorem passes {a : ℝ} {out : V → ℝ}
    (s : Solved E P d) (t : Solved F P f)
    (bound : ∀ u v w, F u v w → d v ≤ d u+w)
    (step : 0 < a) (r : Solved E (fun v c => P v c ∧ c < f v+a) out) :
    out = d := by
  apply sufficient s r (fun _ _ h => h.1)
  intro v c h eq
  exact ⟨h,by linarith [envelope s t bound v]⟩

/-- Only placements of live starting prices need to pass. -/
theorem certify {R : Labels V} {out : V → ℝ}
    (s : Solved E P d) (r : Solved E R out)
    (sub : ∀ v c, R v c → P v c)
    (covered : ∀ v c, P v c → out v ≤ c) :
    out = d := by
  have incl (x t) (p : Walk E R x t) : Walk E P x t := by
    induction p with
    | start a => exact .start (sub _ _ a)
    | step _ e ih => exact .step ih e
  have via (x t) (p : Walk E P x t) : out x ≤ t := by
    induction p with
    | start a => exact covered _ _ a
    | step _ e ih => linarith [feasible r e]
  funext v
  exact le_antisymm (via _ _ (s.seen v)) (s.all _ _ (incl _ _ (r.seen v)))

theorem cells {a w x z : ℝ} (lo : a ≤ w) (hi : w ≤ a+a)
    (first : x ≤ z) (last : z < x+a) :
    (x+a ≤ z+w ∧ z+w < x+a+a) ∨ (x+a+a ≤ z+w ∧ z+w < x+a+a+a) := by
  rcases lt_or_ge (z+w) (x+a+a) with l|l
  · exact Or.inl ⟨by linarith,l⟩
  · exact Or.inr ⟨l,by linarith⟩

#print axioms feasible
#print axioms envelope
#print axioms tight_lift
#print axioms sufficient
#print axioms passes
#print axioms certify
#print axioms cells
end
end CycleSSSP.RelayClock
