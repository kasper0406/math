import TimeCover

namespace CycleSSSP.Appointments.Grid
noncomputable section

def Slot (p s : ℝ) (b : ℕ) (t : ℝ) :=
  ∃ j : ℕ, j ≤ 2*b ∧ t = p-b*s+j*s

theorem back {p s z : ℝ} {b : ℕ} (pos : 0 < s) (h : |p-z| ≤ b*s) :
    ∃ t, Slot p s b t ∧ z-s < t ∧ t ≤ z := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨j,l,a,c⟩ := step_cover (w:=s) (x:=z-s) (l:=p-b*s) (2*b)
      (by linarith) (by push_cast; linarith)
  exact ⟨_,⟨j,l,rfl⟩,a,by linarith⟩

theorem center (p s : ℝ) (b : ℕ) : Slot p s b p :=
  ⟨b,by omega,by linarith⟩

theorem fits {p s x w : ℝ} {b : ℕ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (h : (s ≤ w ∧ |p-(x+w)| ≤ b*s) ∨ p = x+w) :
    ∃ t, Slot p s b t ∧ Window x w t := by
  rcases h with ⟨le,small⟩|r
  · rcases hs.eq_or_lt with hz|hz
    · subst s
      have r : p = x+w := by simpa [sub_eq_zero] using small
      refine ⟨p,center _ _ _,r.le,?_⟩
      rcases hw.eq_or_lt with e|e
      · exact Or.inr ⟨e.symm,by linarith⟩
      exact Or.inl (by linarith)
    obtain ⟨t,a,l,u⟩ := back hz small
    exact ⟨t,a,u,Or.inl (by linarith)⟩
  refine ⟨p,center _ _ _,r.le,?_⟩
  rcases hw.eq_or_lt with e|e
  · exact Or.inr ⟨e.symm,by linarith⟩
  exact Or.inl (by linarith)

variable {V : Type} (E : Graph V) (p s d a : V → ℝ) (b : ℕ)

inductive Route : V → Prop
  | start {x} : a x = d x → Route x
  | step {x y w} : Route x → E x y w → d y = d x+w →
      ((s y ≤ w ∧ |p y-d y| ≤ b*s y) ∨ p y = d y) → Route y

structure Table (f : V → ℝ → ℝ) (out : V → ℝ) (rank : V → ℕ) : Prop where
  acyclic : ∀ x y, E x y 0 → rank x < rank y
  safe : ∀ x, d x ≤ out x ∧ out x ≤ a x
  last : ∀ x t, Slot (p x) (s x) b t → out x ≤ f x t
  seed : ∀ x y w u, E x y w → Slot (p y) (s y) b u → f y u ≤ a x+w
  send : ∀ x y w t u, E x y w → Slot (p x) (s x) b t → Slot (p y) (s y) b u →
    (t < u ∨ (t = u ∧ rank x < rank y)) → f y u ≤ f x t+w

variable {E p s d a b} {f : V → ℝ → ℝ} {out : V → ℝ} {rank : V → ℕ}

theorem correct (pos : Nonneg E) (scale : ∀ v, 0 ≤ s v)
    (tab : Table E p s d a b f out rank) {y : V} (path : Route E p s d a b y) :
    out y = d y ∧
    (a y = d y ∨ ∃ u, Slot (p y) (s y) b u ∧ u ≤ d y ∧ f y u ≤ d y) := by
  induction path with
  | @start x h => exact ⟨le_antisymm ((tab.safe _).2.trans_eq h) (tab.safe _).1,Or.inl h⟩
  | @step x y w _ e tight g ih =>
    rw [tight] at g
    obtain ⟨u,slot,lo,h⟩ := fits (pos x y w e) (scale _) g
    have pay : f y u ≤ d y := by
      rcases ih.2 with done|⟨t,sx,upper,val⟩
      · rw [tight,← done]
        exact tab.seed x y w u e slot
      have earlier : t < u ∨ (t = u ∧ rank x < rank y) := by
        rcases h with l|⟨zero,eq⟩
        · exact Or.inl (upper.trans_lt l)
        rcases upper.eq_or_lt with same|l
        · exact Or.inr ⟨same.trans eq.symm,tab.acyclic _ _ (zero ▸ e)⟩
        exact Or.inl (l.trans_eq eq.symm)
      linarith [tab.send x y w t u e sx slot earlier]
    exact ⟨le_antisymm ((tab.last _ _ slot).trans pay) (tab.safe _).1,
      Or.inr ⟨u,slot,lo.trans_eq tight.symm,pay⟩⟩

#print axioms back
#print axioms center
#print axioms fits
#print axioms correct
end
end CycleSSSP.Appointments.Grid
