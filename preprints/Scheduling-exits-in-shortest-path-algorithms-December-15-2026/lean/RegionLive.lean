import RegionBase

namespace CycleSSSP.Region
noncomputable section
variable {V : Type} {L X : Graph V} {P I J : Labels V} {H F : V → Prop}

/-- Entries remember all earlier local extensions out of retired
vertices. New incoming offers can decrease them further. -/
def Saved (L X : Graph V) (P : Labels V) (H : V → Prop) (I : Labels V) :=
  ∀ x y c w, H x → Walk (Full L X) P x c → L x y w →
    ∃ z, I y z ∧ z ≤ c+w

theorem skip (s : State L X P H I) (keep : Saved L X P H I)
    {x : V} {c : ℝ} (p : Walk L I x c) : Upper (Stop L H) I x c := by
  induction p with
  | start a => exact ⟨_,.start a,le_rfl⟩
  | @step u v z w q e ih =>
    by_cases retired : H u
    · obtain ⟨_,m,b⟩ := keep _ _ _ _ retired (sound s q) e
      exact ⟨_,.start m,b⟩
    · obtain ⟨_,m,b⟩ := ih
      exact ⟨_,.step m ⟨e,retired⟩,by linarith⟩

theorem trim (s : State L X P H I) (keep : Saved L X P H I)
    {x : V} {c : ℝ} : Known (Stop L H) I x c ↔ Known L I x c := by
  constructor
  · intro k
    refine ⟨unstop k.1,?_⟩
    intro z b
    obtain ⟨_,a,h⟩ := skip s keep b
    exact (k.2 _ a).trans h
  · intro k
    obtain ⟨_,a,h⟩ := skip s keep k.1
    exact ⟨(le_antisymm h (k.2 _ (unstop a))) ▸ a,fun _ e => k.2 _ (unstop e)⟩

/-- After local closure, every entry is kept or lowered. The retired set
only grows and newly retired labels are exact. -/
theorem remember (keep : Saved L X P H I)
    (exactNew : ∀ x, F x → ¬ H x → ∃ d, Known L I x d ∧ Opt L X P x d)
    (store : ∀ y c, Walk L I y c → ∃ z, J y z ∧ z ≤ c) :
    Saved L X P F J := by
  intro x y c w retired p edge
  by_cases old : H x
  · obtain ⟨_,a,h⟩ := keep _ _ _ _ old p edge
    obtain ⟨_,q,e⟩ := store _ _ (.start a)
    exact ⟨_,q,e.trans h⟩
  · obtain ⟨d,k,o⟩ := exactNew x retired old
    obtain ⟨_,a,h⟩ := store _ _ (.step k.1 edge)
    exact ⟨_,a,by linarith [o.2 _ p]⟩

/-- A vertex that survives a visit has true distance at least its key. -/
theorem survives (nn : Nonneg (Full L X)) (s : State L X P H I)
    {x : V} {c t : ℝ} (low : ∀ z k, Offer L X H I z k → t ≤ k)
    (send : Known L I x c → c ≤ t → F x) (openX : ¬ F x)
    (o : Opt L X P x c) : t ≤ c := by
  by_contra! h
  exact openX (send (ready nn s low o h) h.le)

#print axioms skip
#print axioms trim
#print axioms remember
#print axioms survives
end
end CycleSSSP.Region
