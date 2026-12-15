import WindowBase

namespace WindowSSSP
noncomputable section
variable {V : Type} {d : V → ℝ} {E : Arcs V} {S : V → Prop}
    {A B T : ℝ} {Q R D F : Offers V}

/-- A pending offer is either an entry or a relaxation from a settled tail. -/
def Pending (E : Arcs V) (Q D : Offers V) (v : V) (c : ℝ) :=
  Q v c ∨ ∃ u z w, D u z ∧ E u v w ∧ c = z+w

/-- After a time cut, retain a dominating offer per remaining head.
Fields refer only to labels and the graph, never to the optimum. -/
structure Delivery (E : Arcs V) (S : V → Prop) (B : ℝ) (Q D R : Offers V) : Prop where
  sound : ∀ v c, R v c → S v ∧ (¬ ∃ z, D v z) ∧ Pending E Q D v c ∧ c < B
  keep : ∀ v c, S v → (¬ ∃ z, D v z) → Pending E Q D v c → c < B → ∃ z, R v z ∧ z ≤ c

def Triangle (d : V → ℝ) (E : Arcs V) :=
  ∀ u v w, E u v w → 0 ≤ w ∧ d v ≤ d u + w

theorem earlier (h : Cover d E S A B Q) (t : T ≤ B) :
    Cover d E S A T (fun x c => Q x c ∧ c < T) := by
  constructor
  · rintro x z ⟨q,a⟩
    obtain ⟨⟨b,c,_⟩,g,_⟩ := h.safe x z q
    exact ⟨⟨b,c,g.trans_lt a⟩,g,a⟩
  · intro x l
    have low := l.2.2
    have w := h.all x ⟨l.1,l.2.1,low.trans_le t⟩
    clear l
    induction w with
    | start a q => exact .start ⟨a.1,a.2.1,low⟩ ⟨q,low⟩
    | step _ e p eq a ih => exact .step (ih (by linarith)) e p eq ⟨a.1,a.2.1,low⟩

theorem later (h : Cover d E S A B Q) (a : A ≤ T)
    (tr : Triangle d E) (guard : ∀ v, S v → A ≤ d v) (done : Exact d S A T D)
    (pass : Delivery E S B Q D R) : Cover d E S T B R := by
  have safe (v z) (r : R v z) : Live d S T B v ∧ d v ≤ z ∧ z < B := by
    obtain ⟨here,fresh,p,lt⟩ := pass.sound _ _ r
    have raw : S v ∧ A ≤ d v ∧ d v ≤ z := by
      rcases p with q|⟨u,x,w,m,e,rfl⟩
      · obtain ⟨l,b,_⟩ := h.safe _ _ q
        exact ⟨l.1,l.2.1,b⟩
      · obtain ⟨_,rfl⟩ := (done _ _).mp m
        exact ⟨here,guard _ here,(tr _ _ _ e).2⟩
    have high : T ≤ d v := by
      by_contra! no
      exact fresh ⟨d v,(done _ _).mpr ⟨⟨raw.1,raw.2.1,no⟩,rfl⟩⟩
    exact ⟨⟨raw.1,high,raw.2.2.trans_lt lt⟩,raw.2.2,lt⟩
  have get (v) (l : Live d S T B v) (p : Pending E Q D v (d v)) : R v (d v) := by
    have free : ¬ ∃ z, D v z := by
      rintro ⟨z,m⟩
      exact (lt_irrefl _) (((done _ _).mp m).1.2.2.trans_le l.2.1)
    obtain ⟨z,r,b⟩ := pass.keep _ _ l.1 free p l.2.2
    exact (le_antisymm b (safe _ _ r).2.1) ▸ r
  refine ⟨safe,?_⟩
  intro v l
  have high := l.2.1
  have w := h.all v ⟨l.1,a.trans high,l.2.2⟩
  clear l
  induction w with
  | start b q =>
    have l := And.intro b.1 (And.intro high b.2.2)
    exact .start l (get _ l (Or.inl q))
  | @step u v w prev e p eq b ih =>
    have l := And.intro b.1 (And.intro high b.2.2)
    by_cases low : d u < T
    · have m := (done u (d u)).mpr ⟨⟨prev.live.1,prev.live.2.1,low⟩,rfl⟩
      exact .start l (get _ l (Or.inr ⟨u,_,w,m,e,eq.symm⟩))
    · exact .step (ih (le_of_not_gt low)) e p eq l

theorem combine (a : A ≤ T) (b : T ≤ B) (left : Exact d S A T D)
    (right : Exact d S T B F) : Exact d S A B (fun v z => D v z ∨ F v z) := by
  intro v z
  simp only [left v z,right v z]
  constructor
  · rintro (⟨l,e⟩|⟨l,e⟩)
    · exact ⟨⟨l.1,l.2.1,l.2.2.trans_le b⟩,e⟩
    · exact ⟨⟨l.1,a.trans l.2.1,l.2.2⟩,e⟩
  · rintro ⟨l,e⟩
    rcases lt_or_ge (d v) T with x|x
    · exact Or.inl ⟨⟨l.1,l.2.1,x⟩,e⟩
    · exact Or.inr ⟨⟨l.1,x,l.2.2⟩,e⟩

/-- Propagate through a one-way spatial partition in the same interval. -/
theorem downstream {C : V → Prop} (h : Cover d E S A B Q)
    (tr : Triangle d E) (guard : ∀ v, S v → A ≤ d v)
    (done : Exact d (fun x => S x ∧ C x) A B D)
    (pass : Delivery E S B Q D R) :
    Cover d E (fun x => S x ∧ ¬ C x) A B R := by
  have safe (v z) (r : R v z) :
      Live d (fun x => S x ∧ ¬ C x) A B v ∧ d v ≤ z ∧ z < B := by
    obtain ⟨here,fresh,p,lt⟩ := pass.sound _ _ r
    have le : d v ≤ z := by
      rcases p with q|⟨u,x,w,m,e,rfl⟩
      · exact (h.safe _ _ q).2.1
      · obtain ⟨_,rfl⟩ := (done _ _).mp m
        exact (tr _ _ _ e).2
    have away (c : C v) := fresh ⟨d v,(done _ _).mpr
      ⟨⟨⟨here,c⟩,guard _ here,le.trans_lt lt⟩,rfl⟩⟩
    exact ⟨⟨⟨here,away⟩,guard _ here,le.trans_lt lt⟩,le,lt⟩
  have get (v) (l : Live d (fun x => S x ∧ ¬ C x) A B v)
      (p : Pending E Q D v (d v)) : R v (d v) := by
    have free : ¬ ∃ z, D v z := by
      rintro ⟨z,m⟩
      exact l.1.2 ((done _ _).mp m).1.1.2
    obtain ⟨z,r,b⟩ := pass.keep _ _ l.1.1 free p l.2.2
    exact (le_antisymm b (safe _ _ r).2.1) ▸ r
  refine ⟨safe,?_⟩
  intro v l
  have away := l.1.2
  have w := h.all v ⟨l.1.1,l.2⟩
  clear l
  induction w with
  | start b q =>
    have l := And.intro (And.intro b.1 away) b.2
    exact .start l (get _ l (Or.inl q))
  | @step u v w prev e p eq b ih =>
    have l := And.intro (And.intro b.1 away) b.2
    by_cases c : C u
    · have m := (done u (d u)).mpr ⟨⟨⟨prev.live.1,c⟩,prev.live.2⟩,rfl⟩
      exact .start l (get _ l (Or.inr ⟨u,_,w,m,e,eq.symm⟩))
    · exact .step (ih c) e p eq l

#print axioms downstream
#print axioms earlier
#print axioms later
#print axioms combine
end
end WindowSSSP
