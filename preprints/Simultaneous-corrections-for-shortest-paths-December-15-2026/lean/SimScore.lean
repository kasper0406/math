import SimPrefix
namespace CycleSSSP.Front
open CycleSSSP.Prediction CycleSSSP.Runs
noncomputable section

variable {V : Type} (E : Graph V) (P D Q : Labels V) (r : V → ℕ) (h : V → ℝ)

def Precedes (x : V) (t : ℝ) (y : V) (s : ℝ) :=
  Earlier r x (t-h x) y (s-h y)

def Missing (x : V) (t : ℝ) :=
  Least (Walk E P) x t ∧ ¬ Beats Q x t

/-- Only one earlier tight predecessor is required when the one-step
table has missed the optimum. -/
def Witnesses :=
  ∀ y s, Missing E P Q y s →
    ∃ x t w, Least (Walk E P) x t ∧ E x y w ∧ s = t+w ∧ Precedes r h x t y s

def Signal (y : V) (s : ℝ) :=
  ¬ Beats Q y s ∧ ∃ x t w, Active D Q x t ∧ E x y w ∧ s = t+w ∧ Precedes r h x t y s

variable {E P D Q r h} {x y : V} {s t : ℝ}

/-- The first missed true answer is visible by testing only extensions
which move forward in score, even for an inconsistent forecast. -/
theorem visible (real : Actual E P D) (one : Once E P D Q)
    (existsMin : ∀ a c, Candidate E P D a c → ∃ z, Q a z)
    (tree : Witnesses E P Q r h) (miss : Missing E P Q y s)
    (before : ∀ a c, Precedes r h a c y s → ¬Missing E P Q a c) :
    Signal E D Q r h y s := by
  obtain ⟨a,c,w,opt,e,rfl,lt⟩ := tree _ _ miss
  have yes : Beats Q a c := Classical.byContradiction fun no => before a c lt ⟨opt,no⟩
  obtain ⟨z,f,l⟩ := yes
  have eq := le_antisymm l (opt.2 _ (attained real one _ _ f))
  subst z
  refine ⟨miss.2,a,c,w,⟨f,?_⟩,e,rfl,lt⟩
  rintro ⟨u,d,le⟩
  have ext : Candidate E P D y (u+w) := Or.inr (Or.inr ⟨_,_,_,d,e,rfl⟩)
  obtain ⟨v,q⟩ := existsMin _ _ ext
  exact miss.2 ⟨v,q,(((one _ _).mp q).2 _ ext).trans (by linarith)⟩

/-- A real improvement cannot give a false early boundary. -/
theorem no_earlier (real : Actual E P D) (one : Once E P D Q)
    (best : ∀ a u, Walk E P a u → ∃ c, Least (Walk E P) a c)
    (before : ∀ a c, Precedes r h a c y s → ¬Missing E P Q a c)
    (lt : Precedes r h x t y s) :
    ¬ Signal E D Q r h x t := by
  rintro ⟨bad,u,z,w,⟨d,_⟩,e,rfl,_⟩
  have walk := Walk.step (attained real one _ _ d) e
  obtain ⟨c,opt⟩ := best _ _ walk
  have le := opt.2 _ walk
  apply before x c (Runs.lower (show _ - h x ≤ _ - h x from sub_le_sub le le_rfl) lt)
  refine ⟨opt,?_⟩
  rintro ⟨v,q,l⟩
  exact bad ⟨v,q,l.trans le⟩

theorem forecast_batch (real : Actual E P D) (one : Once E P D Q)
    (before : ∀ a c, Precedes r h a c y s → ¬Missing E P Q a c)
    (best : ∀ a u, Walk E P a u → ∃ c, Least (Walk E P) a c)
    (lt : Precedes r h x t y s) :
    Active D Q x t ↔ Need E P D x t := by
  constructor
  · rintro ⟨q,no⟩
    obtain ⟨c,opt⟩ := best _ _ (attained real one _ _ q)
    have le := opt.2 _ (attained real one _ _ q)
    have yes : Beats Q x c := Classical.byContradiction fun h0 =>
      before x c (Runs.lower (show _ - h x ≤ _ - h x from sub_le_sub le le_rfl) lt) ⟨opt,h0⟩
    obtain ⟨v,f,l⟩ := yes
    have e : t = c := le_antisymm ((single one q f).le.trans l) le
    exact ⟨e.symm ▸ opt,no⟩
  · rintro ⟨opt,no⟩
    have yes : Beats Q x t := Classical.byContradiction fun h0 => before _ _ lt ⟨opt,h0⟩
    obtain ⟨v,f,l⟩ := yes
    have e := le_antisymm l (opt.2 _ (attained real one _ _ f))
    exact ⟨e ▸ f,no⟩

#print axioms visible
#print axioms no_earlier
#print axioms forecast_batch
end
end CycleSSSP.Front
