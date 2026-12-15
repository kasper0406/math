import CycleCut

/- A scan can omit labels, but every reported value must be attainable.
An improving offer may come directly from a seed, even at an isolated vertex. -/
namespace CycleSSSP.Prediction
noncomputable section
variable {V : Type} (E : Graph V) (P D : Labels V)

def Beats (v : V) (z : ℝ) := ∃ t, D v t ∧ t ≤ z

def Gap (v : V) (z : ℝ) := Offer E P D v z ∧ ¬ Beats D v z

def First (v : V) (z : ℝ) :=
  Gap E P D v z ∧ ∀ x t, Gap E P D x t → z ≤ t

structure Checked (covered : Labels V) : Prop where
  actual : ∀ v z, D v z → Walk E P v z
  unique : ∀ v z t, D v z → D v t → z = t
  closed : ∀ v z, Least (Offer E P D) v z → covered v z → Beats D v z

variable {E P D} {C : Labels V} {v : V} {z : ℝ}

theorem beats_offer (o : Offer E P D v z) (h : ¬ Gap E P D v z) :
    Beats D v z := by
  by_contra b
  exact h ⟨o,b⟩

theorem below_gap (nn : Nonneg E) {B : ℝ}
    (no : ∀ x t, t < B → ¬ Gap E P D x t)
    (w : Walk E P v z) (lt : z < B) : Beats D v z := by
  induction w with
  | start a => exact beats_offer (Or.inl a) (no _ _ lt)
  | @step x y s a _ edge ih =>
    obtain ⟨c,d,le⟩ := ih (by linarith [nn _ _ _ edge])
    obtain ⟨t,m,h⟩ := beats_offer (Or.inr ⟨x,c,a,d,edge,rfl⟩)
      (no y (c+a) (by linarith))
    exact ⟨t,m,by linarith⟩

theorem first_least (g : First E P D v z) : Least (Offer E P D) v z := by
  refine ⟨g.1.1,?_⟩
  intro t o
  by_contra! h
  obtain ⟨u,d,b⟩ := beats_offer o (fun gap => (g.2 v t gap).not_gt h)
  exact g.1.2 ⟨u,d,b.trans h.le⟩

theorem first_exact (nn : Nonneg E) (s : Checked E P D C)
    (g : First E P D v z) : Least (Walk E P) v z ∧ ¬ C v z := by
  refine ⟨⟨?_,?_⟩,fun h => g.1.2 (s.closed v z (first_least g) h)⟩
  · rcases g.1.1 with a|⟨x,t,w,d,e,rfl⟩
    · exact .start a
    · exact .step (s.actual _ _ d) e
  · intro t w
    by_contra! h
    obtain ⟨r,d,b⟩ := below_gap nn (fun x c lt gap => (g.2 x c gap).not_gt lt) w h
    exact g.1.2 ⟨r,d,b.trans h.le⟩

theorem finished (nn : Nonneg E) (s : Checked E P D C)
    (done : ∀ x t, ¬ Gap E P D x t) : D v z ↔ Least (Walk E P) v z := by
  have good (x c) (p : Walk E P x c) : Beats D x c :=
    below_gap (B := c+1) nn (fun y t _ => done y t) p (by linarith)
  constructor
  · intro a
    refine ⟨s.actual _ _ a,?_⟩
    intro t w
    obtain ⟨r,d,h⟩ := good _ _ w
    exact (s.unique _ _ _ a d).le.trans h
  · rintro ⟨w,h⟩
    obtain ⟨r,d,l⟩ := good _ _ w
    exact (le_antisymm l (h _ (s.actual _ _ d))) ▸ d

#print axioms beats_offer
#print axioms below_gap
#print axioms first_least
#print axioms first_exact
#print axioms finished
end
end CycleSSSP.Prediction
