import CycleBase

namespace CycleSSSP.Gate
noncomputable section
variable {V : Type} (E : Graph V) (P : Labels V) (even : V → Prop)

/-- The first even position of a walk is its start or one step away. -/
def First : Labels V := fun x z =>
  even x ∧ (P x z ∨ ∃ u a w, P u a ∧ E u x w ∧ z = a+w)

def Jump : Graph V := fun x y w =>
  even x ∧ even y ∧ ∃ t a b, E x t a ∧ E t y b ∧ w = a+b

/-- Only sources that have already crossed a pair of edges recurse. -/
def Paid : Labels V := fun y z =>
  ∃ x c w, First E P even x c ∧ Jump E even x y w ∧ z = c+w

def AtEven : Labels V := fun x z =>
  First E P even x z ∨ Walk (Jump E even) (Paid E P even) x z

def Expand : Labels V := fun x z =>
  P x z ∨ AtEven E P even x z ∨
    ∃ u a w, AtEven E P even u a ∧ E u x w ∧ z = a+w

variable {E P even} {x y : V} {a z w : ℝ}

theorem first_walk (v : First E P even x z) : Walk E P x z := by
  rcases v.2 with t|⟨u,b,c,p,e,rfl⟩
  · exact .start t
  · exact .step (.start p) e

theorem jump_walk (v : Walk E P x z) (j : Jump E even x y w) :
    Walk E P y (z+w) := by
  obtain ⟨_,_,u,b,c,f,g,rfl⟩ := j
  rw [← add_assoc]
  exact .step (.step v f) g

theorem even_walk (p : AtEven E P even x z) : Walk E P x z := by
  rcases p with v|v
  · exact first_walk v
  induction v with
  | start s =>
    obtain ⟨u,b,c,f,j,rfl⟩ := s
    exact jump_walk (first_walk f) j
  | step _ j ih => exact jump_walk ih j

theorem join (v : AtEven E P even x z) (j : Jump E even x y w) :
    AtEven E P even y (z+w) := by
  right
  rcases v with v|v
  · exact .start ⟨_,_,_,v,j,rfl⟩
  · exact .step v j

theorem even_end (p : AtEven E P even x z) : even x := by
  rcases p with v|v
  · exact v.1
  cases v with
  | start s =>
    obtain ⟨_,_,_,_,j,_⟩ := s
    exact j.2.1
  | step _ j => exact j.2.1

theorem unpack (alt : ∀ u v c, E u v c → (even v ↔ ¬even u))
    (p : Walk E P x z) :
    (even x → AtEven E P even x z) ∧
    (¬even x → P x z ∨ ∃ u b c, AtEven E P even u b ∧ E u x c ∧ z = b+c) := by
  induction p with
  | start s => exact ⟨fun h => Or.inl ⟨h,Or.inl s⟩,fun _ => Or.inl s⟩
  | @step u v b c _ e ih =>
    constructor
    · intro hv
      rcases ih.2 ((alt _ _ _ e).mp hv) with t|⟨r,k,l,h,f,rfl⟩
      · exact Or.inl ⟨hv,Or.inr ⟨_,_,_,t,e,rfl⟩⟩
      · rw [add_assoc]
        exact join h ⟨even_end h,hv,_,_,_,f,e,rfl⟩
    · intro hv
      have hu : even u := by
        by_contra n
        exact hv ((alt _ _ _ e).mpr n)
      exact Or.inr ⟨_,_,_,ih.1 hu,e,rfl⟩

theorem expansion (alt : ∀ u v c, E u v c → (even v ↔ ¬even u)) :
    Walk E P x z ↔ Expand E P even x z := by
  constructor
  · intro p
    by_cases h : even x
    · exact Or.inr (Or.inl ((unpack alt p).1 h))
    rcases (unpack alt p).2 h with s|s
    · exact Or.inl s
    · exact Or.inr (Or.inr s)
  · rintro (s|s|⟨_,_,_,h,f,rfl⟩)
    · exact .start s
    · exact even_walk s
    · exact .step (even_walk h) f

def Closed (E : Graph V) (old : V → ℝ) :=
  ∀ u v c, E u v c → old v ≤ old u+c

theorem closed_jump {old : V → ℝ} (p : Closed E old) :
    Closed (Jump E even) old := by
  rintro u v _ ⟨_,_,t,b,c,f,g,rfl⟩
  linarith [p _ _ _ f,p _ _ _ g]

theorem prune {old : V → ℝ} (p : Closed E old) (e : E x y w)
    (win : z+w < old y) : z < old x := by
  linarith [p _ _ _ e]

theorem dominated (e : E x y w) (better : a ≤ z) (v : Walk E P x a) :
    Upper E P y (z+w) := ⟨_,.step v e,by linarith⟩

#print axioms first_walk
#print axioms jump_walk
#print axioms even_walk
#print axioms join
#print axioms even_end
#print axioms unpack
#print axioms expansion
#print axioms closed_jump
#print axioms prune
#print axioms dominated
end
end CycleSSSP.Gate
