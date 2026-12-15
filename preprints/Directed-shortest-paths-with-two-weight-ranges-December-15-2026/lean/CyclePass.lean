import CycleCut
namespace CycleSSSP
noncomputable section
variable {V : Type} (E : Graph V) (P : Labels V) (B : ℝ)

/-- A scan of all edges can use intermediate updates in any order.
Only domination of offers from the previous pass is required. -/
inductive Scans : ℕ → Labels V → Prop
  | start {D} (sound : ∀ x z, D x z → P x z ∧ z < B)
      (seeds : ∀ x z, P x z → z < B → ∃ t, D x t ∧ t ≤ z) : Scans 0 D
  | pass {i D F} (prev : Scans i D)
      (sound : ∀ x z, F x z → Walk E P x z ∧ z < B)
      (relax : ∀ x z, Offer E P D x z → z < B → ∃ t, F x t ∧ t ≤ z) :
      Scans (i+1) F

variable {E P B} {D : Labels V} {A a c : ℝ} {i : ℕ} {v : V}

theorem passes_cover (pos : 0 < a) (floor : ∀ x y w, E x y w → a ≤ w)
    (start : ∀ x z, P x z → A ≤ z) (r : Scans E P B i D)
    (p : Walk E P v c) (lt : c < B) (budget : c < A+((i : ℝ)+1)*a) :
    ∃ t, D v t ∧ t ≤ c := by
  induction p generalizing i D with
  | start q =>
    cases r with
    | start _ seeds => exact seeds _ _ q lt
    | pass _ _ relax => exact relax _ _ (Or.inl q) lt
  | @step u v z w prev edge ih =>
    have cost := floor _ _ _ edge
    cases r with
    | start =>
      have low : A ≤ z := by
        clear ih lt budget edge cost
        induction prev with
        | start q => exact start _ _ q
        | step _ e h => linarith [floor _ _ _ e]
      rw [Nat.cast_zero] at budget
      linarith
    | @pass j G F before _ relax =>
      rw [Nat.cast_add,Nat.cast_one] at budget
      obtain ⟨x,m,b⟩ := ih before (by linarith) (by linarith)
      obtain ⟨y,q,t⟩ := relax _ _ (Or.inr ⟨_,_,_,m,edge,rfl⟩) (by linarith)
      exact ⟨_,q,by linarith⟩

theorem finish_scans (pos : 0 < a) (floor : ∀ x y w, E x y w → a ≤ w)
    (start : ∀ x z, P x z → A ≤ z) (r : Scans E P B i D)
    (span : B ≤ A+((i : ℝ)+1)*a) (single : ∀ x c z, D x c → D x z → c = z) :
    Solves E P B D := by
  refine ⟨?_,?_,single⟩
  · intro x z m
    cases r with
    | start sound _ => exact ⟨.start (sound _ _ m).1,(sound _ _ m).2⟩
    | pass _ sound _ => exact sound _ _ m
  · intro x z p lt
    exact passes_cover pos floor start r p lt (lt.trans_le span)

#print axioms passes_cover
#print axioms finish_scans
end
end CycleSSSP
