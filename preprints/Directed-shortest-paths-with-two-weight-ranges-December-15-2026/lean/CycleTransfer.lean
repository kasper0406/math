import CycleRegion
import CycleSchedule

namespace CycleSSSP
noncomputable section
variable {V : Type} {E : Graph V} {P Q D F : Labels V} {S H : V → Prop} {A B a : ℝ}

theorem restart (nn : Nonneg E) (d : Solves (Stop E H) P B D)
    (s : Sweep E P H D Q) (f : Solves E Q B F) :
    Solves E P B (Least (fun v z => D v z ∨ F v z)) := by
  constructor
  · intro x z m
    have b := (combine nn d s f).mp m
    exact ⟨b.1,b.2.1⟩
  · intro x z p lt
    have has : ∃ t, (D x t ∨ F x t) ∧ t ≤ z := by
      rcases first_visit nn d s p lt with w|⟨c,w,h⟩
      · obtain ⟨y,m,b⟩ := d.covers _ _ w lt
        exact ⟨_,Or.inl m,b⟩
      · obtain ⟨y,m,b⟩ := f.covers _ _ w (h.trans_lt lt)
        exact ⟨_,Or.inr m,b.trans h⟩
    obtain ⟨t,m,le⟩ := has
    have sel : ∃ u, Least (fun v c => D v c ∨ F v c) x u := by
      by_cases existsD : ∃ y, D x y
      · obtain ⟨y,l⟩ := existsD
        by_cases existsF : ∃ r, F x r
        · obtain ⟨r,h⟩ := existsF
          rcases le_total y r with t|t
          · refine ⟨y,Or.inl l,?_⟩
            rintro u (i|i)
            · exact (d.unique _ _ _ l i).le
            · exact t.trans (f.unique _ _ _ h i).le
          · refine ⟨r,Or.inr h,?_⟩
            rintro u (i|i)
            · exact t.trans (d.unique _ _ _ l i).le
            · exact (f.unique _ _ _ h i).le
        · refine ⟨y,Or.inl l,?_⟩
          rintro u (i|i)
          · exact (d.unique _ _ _ l i).le
          · exact False.elim (existsF ⟨u,i⟩)
      · have l : F x t := m.resolve_left (fun h => existsD ⟨_,h⟩)
        refine ⟨t,Or.inr l,?_⟩
        rintro u (i|i)
        · exact False.elim (existsD ⟨_,i⟩)
        · exact (f.unique _ _ _ l i).le
    obtain ⟨y,h⟩ := sel
    exact ⟨_,h,(h.2 _ m).trans le⟩
  · intro x u v h j
    exact le_antisymm (h.2 _ j.1) (j.2 _ h.1)

def Restrict (P : Labels V) (S : V → Prop) (x : V) (c : ℝ) := P x c ∧ S x

theorem upstream (closed : ∀ x y w, E x y w → S y → S x)
    (x : V) (c : ℝ) :
    Walk (Inside E S) (Restrict P S) x c ↔ Walk E P x c ∧ S x := by
  constructor
  · intro w
    induction w with
    | start m => exact ⟨.start m.1,m.2⟩
    | step _ e ih => exact ⟨.step ih.1 e.1,e.2.2⟩
  · rintro ⟨w,m⟩
    induction w with
    | start q => exact .start ⟨q,m⟩
    | step _ e ih =>
      have u := closed _ _ _ e m
      exact .step (ih u) ⟨e,u,m⟩

/-- Processing a source component (or any topological prefix), then the
remainder with the direct offers from the first solve. -/
theorem topo (nn : Nonneg E) (closed : ∀ x y w, E x y w → S y → S x)
    (left : Solves (Inside E S) (Restrict P S) B D)
    (p : Pending E P D Q B)
    (right : Solves (Inside E (fun v => ¬ S v)) Q B F) :
    Solves E P B (fun v z => D v z ∨ F v z) := by
  have side (v c) (m : D v c) := (upstream closed v c).mp (left.attains _ _ m).1
  have off (v c) (m : Q v c) : Walk E P v c ∧ ¬ S v := by
    obtain ⟨free,q,lt⟩ := p.fromEdge _ _ m
    have w : Walk E P v c := by
      rcases q with s|⟨x,z,t,h,e,rfl⟩
      · exact .start s
      · exact .step (side _ _ h).1 e
    refine ⟨w,?_⟩
    intro sv
    obtain ⟨z,l,_⟩ := left.covers _ _ ((upstream closed _ _).mpr ⟨w,sv⟩) lt
    exact free ⟨z,l⟩
  have other (v c) (m : F v c) : Walk E P v c ∧ ¬ S v := by
    have w := (right.attains _ _ m).1
    clear m
    induction w with
    | start s => exact off _ _ s
    | step _ e ih => exact ⟨.step ih.1 e.1,e.2.2⟩
  have reach (x z) (w : Walk E P x z) (lt : z < B) (no : ¬ S x) :
      Upper (Inside E (fun v => ¬ S v)) Q x z := by
    have free (u) (h : ¬ S u) : Free D u := by
      rintro ⟨t,m⟩
      exact h (side _ _ m).2
    induction w with
    | start s =>
      obtain ⟨y,m,b⟩ := p.keep _ _ (free _ no) (Or.inl s) lt
      exact ⟨_,.start m,b⟩
    | @step u v z w prev e ih =>
      have b : z < B := by linarith [nn _ _ _ e]
      by_cases h : S u
      · obtain ⟨x,m,t⟩ := left.covers _ _ ((upstream closed _ _).mpr ⟨prev,h⟩) b
        obtain ⟨y,q,l⟩ := p.keep _ _ (free _ no) (Or.inr ⟨_,_,_,m,e,rfl⟩) (by linarith)
        exact ⟨_,.start q,by linarith⟩
      · obtain ⟨y,r,l⟩ := ih b h
        exact ⟨_,.step r ⟨e,h,no⟩,by linarith⟩
  constructor
  · rintro v c (m|m)
    · exact ⟨(side _ _ m).1,(left.attains _ _ m).2⟩
    · exact ⟨(other _ _ m).1,(right.attains _ _ m).2⟩
  · intro x z w l
    by_cases h : S x
    · obtain ⟨y,m,t⟩ := left.covers _ _ ((upstream closed _ _).mpr ⟨w,h⟩) l
      exact ⟨_,Or.inl m,t⟩
    · obtain ⟨y,w',t⟩ := reach _ _ w l h
      obtain ⟨u,m,b⟩ := right.covers _ _ w' (t.trans_lt l)
      exact ⟨_,Or.inr m,b.trans t⟩
  · rintro x u v (l|l) (r|r)
    · exact left.unique _ _ _ l r
    · exact False.elim ((other _ _ r).2 (side _ _ l).2)
    · exact False.elim ((other _ _ l).2 (side _ _ r).2)
    · exact right.unique _ _ _ l r

#print axioms restart
#print axioms upstream
#print axioms topo
end
end CycleSSSP
