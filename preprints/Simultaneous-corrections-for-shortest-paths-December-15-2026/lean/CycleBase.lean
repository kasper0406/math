import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A capped instance has a collection of starting costs P, directed edges E,
and a strict cost limit B. Vertices without an answer have no record. -/
namespace CycleSSSP
noncomputable section
abbrev Graph (V : Type) := V → V → ℝ → Prop
abbrev Labels (V : Type) := V → ℝ → Prop
variable {V : Type} (E : Graph V) (P : Labels V)

inductive Walk : V → ℝ → Prop
  | start {x z} : P x z → Walk x z
  | step {x y z w} : Walk x z → E x y w → Walk y (z+w)

def Upper (x : V) (c : ℝ) := ∃ z, Walk E P x z ∧ z ≤ c
def Best (B : ℝ) (x : V) (c : ℝ) :=
  Walk E P x c ∧ c < B ∧ ∀ z, Walk E P x z → c ≤ z

structure Solves (B : ℝ) (D : Labels V) : Prop where
  attains : ∀ x c, D x c → Walk E P x c ∧ c < B
  covers : ∀ x c, Walk E P x c → c < B → ∃ z, D x z ∧ z ≤ c
  unique : ∀ x c z, D x c → D x z → c = z

def Nonneg := ∀ x y w, E x y w → 0 ≤ w

/-- All minima, keeping equality as a single cost. -/
def Least (D : Labels V) (x : V) (t : ℝ) :=
  D x t ∧ ∀ z, D x z → t ≤ z

def Stop (H : V → Prop) (x y : V) (w : ℝ) := E x y w ∧ ¬ H x

/-- Every retained entry to H passes an offer at least as good.
The adjusted offers need only dominate actual original walks. -/
structure Sweep (H : V → Prop) (D Q : Labels V) : Prop where
  upper : ∀ v c, Q v c → Upper E P v c
  keep : ∀ v c, H v → D v c → ∃ z, Q v z ∧ z ≤ c

variable {E P} {u v : V} {c B : ℝ} {D Q F : Labels V} {H : V → Prop}

theorem correct (s : Solves E P B D) : D v c ↔ Best E P B v c := by
  constructor
  · intro l
    obtain ⟨p,h⟩ := s.attains _ _ l
    refine ⟨p,h,?_⟩
    intro z w
    by_cases b : z < B
    · obtain ⟨y,m,t⟩ := s.covers _ _ w b
      exact (s.unique _ _ _ l m).le.trans t
    · linarith
  · rintro ⟨p,h,m⟩
    obtain ⟨z,l,t⟩ := s.covers _ _ p h
    exact (le_antisymm t (m _ (s.attains _ _ l).1)) ▸ l

theorem unstop (p : Walk (Stop E H) P v c) : Walk E P v c := by
  induction p with
  | start m => exact .start m
  | step _ e ih => exact .step ih e.1

theorem restore (s : Sweep E P H D Q) (w : Walk E Q v c) : Upper E P v c := by
  induction w with
  | start m => exact s.upper _ _ m
  | step _ e ih =>
    obtain ⟨z,p,h⟩ := ih
    exact ⟨_,.step p e,by linarith⟩

/-- Either the path does not depart a marked vertex, or a new start
dominates the prefix up through its first visit. -/
theorem first_visit (nn : Nonneg E) (d : Solves (Stop E H) P B D)
    (s : Sweep E P H D Q) (p : Walk E P v c) (lt : c < B) :
    Walk (Stop E H) P v c ∨ Upper E Q v c := by
  induction p with
  | start m => exact Or.inl (.start m)
  | @step u v z w prev edge ih =>
    have early : z < B := by linarith [nn _ _ _ edge]
    rcases ih early with a | ⟨y,b,le⟩
    · by_cases h : H u
      · obtain ⟨x,m,r⟩ := d.covers _ _ a early
        obtain ⟨y,q,t⟩ := s.keep _ _ h m
        exact Or.inr ⟨_,.step (.start q) edge,by linarith⟩
      · exact Or.inl (.step a ⟨edge,h⟩)
    · exact Or.inr ⟨_,.step b edge,by linarith⟩

/-- Taking the pointwise minimum after the second solve recovers exactly
the capped optimum. In particular artificial upper offers cannot survive
as erroneous answers. -/
theorem combine (nn : Nonneg E) (d : Solves (Stop E H) P B D)
    (s : Sweep E P H D Q) (f : Solves E Q B F) :
    Least (fun x z => D x z ∨ F x z) v c ↔ Best E P B v c := by
  have dominate (x z) (p : Walk E P x z) (b : z < B) :
      ∃ y, (D x y ∨ F x y) ∧ y ≤ z := by
    rcases first_visit nn d s p b with a|⟨t,a,h⟩
    · obtain ⟨y,m,e⟩ := d.covers _ _ a b
      exact ⟨y,Or.inl m,e⟩
    · obtain ⟨y,m,e⟩ := f.covers _ _ a (h.trans_lt b)
      exact ⟨y,Or.inr m,e.trans h⟩
  have sound (x z) (m : D x z ∨ F x z) : Upper E P x z ∧ z < B := by
    rcases m with l|l
    · obtain ⟨p,h⟩ := d.attains _ _ l
      exact ⟨⟨_,unstop p,le_rfl⟩,h⟩
    · obtain ⟨p,h⟩ := f.attains _ _ l
      exact ⟨restore s p,h⟩
  constructor
  · rintro ⟨m,least⟩
    obtain ⟨⟨z,p,le⟩,lt⟩ := sound _ _ m
    have minimal (y) (w : Walk E P v y) : c ≤ y := by
      by_cases l : y < B
      · obtain ⟨x,h,b⟩ := dominate _ _ w l
        exact (least _ h).trans b
      · linarith
    exact ⟨(le_antisymm le (minimal z p)) ▸ p,lt,minimal⟩
  · rintro ⟨p,b,m⟩
    obtain ⟨x,h,le⟩ := dominate _ _ p b
    have low (z) (l : D v z ∨ F v z) : c ≤ z := by
      obtain ⟨⟨y,w,t⟩,_⟩ := sound _ _ l
      exact (m _ w).trans t
    exact ⟨(le_antisymm le (low x h)) ▸ h,low⟩

#print axioms correct
#print axioms unstop
#print axioms restore
#print axioms first_visit
#print axioms combine
end
end CycleSSSP
