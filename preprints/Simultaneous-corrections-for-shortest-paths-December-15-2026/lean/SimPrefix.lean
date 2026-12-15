import RunKey
namespace CycleSSSP.Front
open CycleSSSP.Prediction CycleSSSP.Runs
noncomputable section

variable {V : Type} (E : Graph V) (P D Q : Labels V) (r : V → ℕ)

def Candidate (x : V) (t : ℝ) := D x t ∨ Offer E P D x t
def Once := ∀ x t, Q x t ↔ Least (Candidate E P D) x t
def Active (x : V) (t : ℝ) := Q x t ∧ ¬ Beats D x t
def Actual := ∀ x t, D x t → Walk E P x t
def Need (x : V) (t : ℝ) := Least (Walk E P) x t ∧ ¬ Beats D x t
def Pick (y : V) (s : ℝ) (x : V) (t : ℝ) :=
  Active D Q x t ∧ Earlier r x t y s
def After (y : V) (s : ℝ) (x : V) (t : ℝ) :=
  Pick D Q r y s x t ∨ (D x t ∧ ¬ ∃ u, Pick D Q r y s x u)

variable {E P D Q r} {x y : V} {s t : ℝ}

theorem attained (real : Actual E P D) (one : Once E P D Q) : Actual E P Q := by
  intro a c h
  rcases ((one _ _).mp h).1 with d|p|⟨b,z,w,d,e,rfl⟩
  · exact real _ _ d
  · exact .start p
  · exact .step (real _ _ d) e

theorem single (one : Once E P D Q) (h : Q x t) (f : Q x s) : t = s :=
  le_antisymm (((one _ _).mp h).2 _ ((one _ _).mp f).1)
    (((one _ _).mp f).2 _ ((one _ _).mp h).1)

/-- It suffices to inspect the active rows. If a smaller missed offer
existed, the generating row would itself be strictly earlier. -/
theorem local_test (pos : Forward r E) (one : Once E P D Q)
    (existsMin : ∀ a c, Candidate E P D a c → ∃ z, Q a z)
    (ok : ∀ a c, Pick D Q r y s a c →
      ∀ b w, E a b w → Earlier r b (c+w) y s → Beats Q b (c+w)) :
    Safe r E P Q y s := by
  have covers (a c) (h : Candidate E P D a c) : Beats Q a c := by
    obtain ⟨v,q⟩ := existsMin a c h
    exact ⟨v,q,((one _ _).mp q).2 _ h⟩
  intro b u lt gap
  apply gap.2
  rcases gap.1 with h|⟨a,c,w,f,e,rfl⟩
  · exact covers _ _ (Or.inr (Or.inl h))
  by_cases h : Beats D a c
  · obtain ⟨z,d,l⟩ := h
    obtain ⟨v,p,j⟩ := covers _ _ (Or.inr (Or.inr ⟨a,z,w,d,e,rfl⟩))
    exact ⟨v,p,by linarith⟩
  exact ok a c ⟨⟨f,h⟩,Runs.trans (pos _ _ _ e c) lt⟩ b w e lt

/-- Characterization of the entire chosen batch, including old labels
which are already optimal and do not have a heap record. -/
theorem batch (pos : Forward r E) (real : Actual E P D) (one : Once E P D Q)
    (safe : Safe r E P Q y s) :
    Pick D Q r y s x t ↔ Need E P D x t ∧ Earlier r x t y s := by
  have eq := fun h : Earlier r x t y s =>
    prefix_iff pos safe (attained real one) (fun _ _ _ => single one) h
  exact ⟨fun ⟨⟨q,d⟩,lt⟩ => ⟨⟨(eq lt).mp q,d⟩,lt⟩,
         fun ⟨⟨l,d⟩,lt⟩ => ⟨⟨(eq lt).mpr l,d⟩,lt⟩⟩

/-- The first omitted true key has no optimal start or one-edge
witness using the pre-batch labels. -/
theorem obstruction (pos : Forward r E) (real : Actual E P D) (one : Once E P D Q)
    (existsMin : ∀ a c, Candidate E P D a c → ∃ z, Q a z)
    (safe : Safe r E P Q y s) (gap : Gap E P Q y s) :
    Need E P D y s ∧ ¬ Candidate E P D y s := by
  have no (u : ℝ) (le : u ≤ s) (f : Candidate E P D y u) : False := by
    obtain ⟨v,q⟩ := existsMin _ _ f
    exact gap.2 ⟨v,q,(((one _ _).mp q).2 _ f).trans le⟩
  refine ⟨⟨first_gap pos safe (attained real one) gap,?_⟩,no s le_rfl⟩
  rintro ⟨u,d,le⟩
  exact no u le (Or.inl d)

/-- Refreshing a prefix preserves walk witnesses and removes exactly
the chosen optimum records from the outstanding work. -/
theorem refresh (pos : Forward r E) (real : Actual E P D) (one : Once E P D Q)
    (safe : Safe r E P Q y s) :
    Actual E P (After D Q r y s) ∧
    ∀ a c, Need E P (After D Q r y s) a c ↔
      Need E P D a c ∧ ¬ Earlier r a c y s := by
  constructor
  · rintro a c (⟨⟨q,_⟩,_⟩|⟨d,_⟩)
    · exact attained real one _ _ q
    · exact real _ _ d
  intro a c
  have change (u) := batch (x:=a) (t:=u) pos real one safe
  by_cases sel : ∃ u, Pick D Q r y s a u
  · obtain ⟨u,h⟩ := sel
    obtain ⟨⟨opt,_⟩,lt⟩ := (change u).mp h
    constructor
    · rintro ⟨best,bad⟩
      exact (bad ⟨u,Or.inl h,opt.2 _ best.1⟩).elim
    · rintro ⟨⟨best,_⟩,later⟩
      exact (later (Runs.lower (best.2 _ opt.1) lt)).elim
  · have same : Beats (After D Q r y s) a c ↔ Beats D a c := by
      constructor
      · rintro ⟨u,h|⟨d,_⟩,le⟩
        · exact (sel ⟨u,h⟩).elim
        · exact ⟨u,d,le⟩
      · rintro ⟨u,d,le⟩
        exact ⟨u,Or.inr ⟨d,sel⟩,le⟩
    unfold Need
    rw [same]
    exact ⟨fun h => ⟨h,fun lt => sel ⟨c,(change c).mpr ⟨h,lt⟩⟩⟩, And.left⟩

#print axioms attained
#print axioms single
#print axioms local_test
#print axioms batch
#print axioms obstruction
#print axioms refresh
end
end CycleSSSP.Front
