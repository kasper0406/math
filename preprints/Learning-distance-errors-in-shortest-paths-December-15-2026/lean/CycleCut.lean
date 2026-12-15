import CycleBase
namespace CycleSSSP
noncomputable section
variable {V : Type} (E : Graph V) (P D Q : Labels V) (B : ℝ)

/-- The original seeds and one-edge extensions of earlier answers. -/
def Offer (x : V) (c : ℝ) :=
  P x c ∨ ∃ u z w, D u z ∧ E u x w ∧ c = z+w

def Free (D : Labels V) (x : V) := ¬ ∃ z, D x z

structure Pending : Prop where
  fromEdge : ∀ x c, Q x c → Free D x ∧ Offer E P D x c ∧ c < B
  keep : ∀ x c, Free D x → Offer E P D x c → c < B → ∃ z, Q x z ∧ z ≤ c

def Inside (U : V → Prop) (x y : V) (w : ℝ) := E x y w ∧ U x ∧ U y

variable {E P D Q B} {U : V → Prop} {A a : ℝ} {F : Labels V} {v : V} {c : ℝ}

/-- The radius condition follows from the hop bound in CycleRegion. -/
def Includes (E : Graph V) (D Q : Labels V) (B : ℝ) (U : V → Prop) :=
  ∀ x z, Walk (Inside E (Free D)) Q x z → z < B → U x

theorem pending_path (d : Solves E P A D) (p : Pending E P D Q B) (q : Q v c) :
    Walk E P v c ∧ A ≤ c := by
  obtain ⟨free,o,_⟩ := p.fromEdge _ _ q
  have w : Walk E P v c := by
    rcases o with s|⟨u,z,t,m,e,rfl⟩
    · exact .start s
    · exact .step (d.attains _ _ m).1 e
  refine ⟨w,?_⟩
  by_contra! h
  obtain ⟨z,m,_⟩ := d.covers _ _ w h
  exact free ⟨z,m⟩

theorem extend_path (d : Solves E P A D) (p : Pending E P D Q B)
    (w : Walk (Inside E U) Q v c) : Walk E P v c := by
  induction w with
  | start s => exact (pending_path d p s).1
  | step _ e ih => exact .step ih e.1

theorem cover_free (nn : Nonneg E) (d : Solves E P A D) (p : Pending E P D Q B)
    (w : Walk E P v c) (lt : c < B) (f : Free D v) :
    Upper (Inside E (Free D)) Q v c := by
  induction w with
  | start s =>
    obtain ⟨z,m,b⟩ := p.keep _ _ f (Or.inl s) lt
    exact ⟨_,.start m,b⟩
  | @step u v z w prev edge ih =>
    by_cases h : Free D u
    · obtain ⟨y,r,b⟩ := ih (by linarith [nn _ _ _ edge]) h
      exact ⟨_,.step r ⟨edge,h,f⟩,by linarith⟩
    · unfold Free at h
      obtain ⟨x,m⟩ := not_not.mp h
      have le := ((correct d).mp m).2.2 z prev
      obtain ⟨y,r,b⟩ := p.keep _ _ f (Or.inr ⟨u,x,w,m,edge,rfl⟩) (by linarith)
      exact ⟨_,.start r,by linarith⟩

theorem restrict_walk (nn : Nonneg E) (r : Includes E D Q B U)
    (w : Walk (Inside E (Free D)) Q v c) (lt : c < B) :
    Walk (Inside E U) Q v c ∧ U v := by
  induction w with
  | start m => exact ⟨.start m,r _ _ (.start m) lt⟩
  | step prev edge ih =>
    obtain ⟨a,b⟩ := ih (by linarith [nn _ _ _ edge.1])
    have u := r _ _ (.step prev edge) lt
    exact ⟨.step a ⟨edge.1,b,u⟩,u⟩

/-- All answers strictly before B are now available. This step also covers
an empty interval and graphs with unreachable vertices. -/
theorem advance (nn : Nonneg E) (order : A ≤ B) (d : Solves E P A D)
    (p : Pending E P D Q B) (r : Includes E D Q B U) (fresh : ∀ x, U x → Free D x)
    (sub : Solves (Inside E U) Q B F) :
    Solves E P B (fun x z => D x z ∨ F x z) := by
  have newFree (x z) (m : F x z) : Free D x := by
    have w := (sub.attains _ _ m).1
    clear m
    cases w with
    | start s => exact (p.fromEdge _ _ s).1
    | step _ e => exact fresh _ e.2.2
  constructor
  · rintro x z (m|m)
    · obtain ⟨w,l⟩ := d.attains _ _ m
      exact ⟨w,l.trans_le order⟩
    · obtain ⟨w,l⟩ := sub.attains _ _ m
      exact ⟨extend_path d p w,l⟩
  · intro x z w l
    by_cases h : Free D x
    · obtain ⟨y,a,le⟩ := cover_free nn d p w l h
      obtain ⟨b,_⟩ := restrict_walk nn r a (le.trans_lt l)
      obtain ⟨u,v,b'⟩ := sub.covers _ _ b (le.trans_lt l)
      exact ⟨u,Or.inr v,b'.trans le⟩
    · unfold Free at h
      obtain ⟨y,a⟩ := not_not.mp h
      exact ⟨y,Or.inl a,((correct d).mp a).2.2 z w⟩
  · rintro x c z (a|a) (b|b)
    · exact d.unique _ _ _ a b
    · exact False.elim (newFree _ _ b ⟨_,a⟩)
    · exact False.elim (newFree _ _ a ⟨_,b⟩)
    · exact sub.unique _ _ _ a b

#print axioms pending_path
#print axioms cover_free
#print axioms restrict_walk
#print axioms advance
end
end CycleSSSP
