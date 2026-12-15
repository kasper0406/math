import CycleBase
namespace CycleSSSP.Appointments
noncomputable section

/-- The arithmetic progression beginning at l contains a point strictly
after x and at most one step beyond x. No floor operation in the solver. -/
theorem step_cover {x l w : ℝ} (n : ℕ)
    (lo : l ≤ x+w) (hi : x < l+n*w) :
    ∃ j : ℕ, j ≤ n ∧ x < l+j*w ∧ l+j*w ≤ x+w := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hi
    exact ⟨0,le_rfl,by simpa using hi,by simpa using lo⟩
  | succ n ih =>
    by_cases h : x < l+n*w
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,by omega,h1,h2⟩
    exact ⟨n+1,le_rfl,hi,by push_cast; linarith⟩

def Emitted (a w : ℝ) (b : ℕ) (t : ℝ) :=
  if w = 0 then t = a else ∃ j : ℕ, j ≤ 2*b+1 ∧ t = a-b*w+j*w

def Window (x w t : ℝ) := t ≤ x+w ∧ (x < t ∨ (w = 0 ∧ t = x))

theorem cover {x p w : ℝ} {b : ℕ} (hw : 0 ≤ w)
    (h : |p-x| ≤ b*w ∨ |p-(x+w)| ≤ b*w) :
    ∃ t, Emitted p w b t ∧ Window x w t := by
  rcases hw.eq_or_lt with e|e
  · subst w
    have d : p = x := by simpa [sub_eq_zero] using h
    exact ⟨p,by simp [Emitted],by simp [Window,d]⟩
  obtain ⟨j,bj,l,r⟩ := step_cover (x:=x) (w:=w) (l:=p-b*w) (2*b+1)
    (by rcases h with z|z <;> linarith [(abs_le.mp z).2])
    (by push_cast; rcases h with z|z <;> linarith [(abs_le.mp z).1])
  exact ⟨_,by simp only [Emitted,ne_of_gt e,↓reduceIte]; exact ⟨j,bj,rfl⟩,r,Or.inl l⟩

variable {V : Type} (E : Graph V) (p d : V → ℝ) (b : ℕ)

def Good (x y : V) (w : ℝ) :=
  |p x-d x| ≤ b*w ∨ |p y-d y| ≤ b*w

def Scheduled (x y : V) (w t : ℝ) :=
  Emitted (p x) w b t ∨ Emitted (p y) w b t

def tag (rank : V → ℕ) (x : V) (w : ℝ) := if w = 0 then rank x+1 else 0

variable {E p d b}

theorem can_send {x y : V} {w : ℝ} (len : 0 ≤ w) (tight : d y = d x+w)
    (g : Good p d b x y w) :
    ∃ t, Scheduled p b x y w t ∧ Window (d x) w t := by
  rcases g with h|h
  · obtain ⟨t,a,k⟩ := cover len (Or.inl h : |p x-d x| ≤ b*w ∨ |p x-(d x+w)| ≤ b*w)
    exact ⟨t,Or.inl a,k⟩
  · rw [tight] at h
    obtain ⟨t,a,k⟩ := cover len (Or.inr h : |p y-d x| ≤ b*w ∨ |p y-(d x+w)| ≤ b*w)
    exact ⟨t,Or.inr a,k⟩

theorem ordered {x y : V} {w c t u : ℝ} {rank : V → ℕ}
    (tight : d y = d x+w) (first : Window (d x) w t) (next : Window (d y) c u)
    (ord : w = 0 → rank x < rank y) :
    t < u ∨ (t = u ∧ tag rank x w < tag rank y c) := by
  have ht := first.1.trans_eq tight.symm
  rcases next.2 with lt|⟨hc,hu⟩
  · exact Or.inl (ht.trans_lt lt)
  subst c
  subst u
  rcases ht.eq_or_lt with r|r
  · right
    refine ⟨r,?_⟩
    by_cases hw : w = 0
    · simpa [tag,hw] using ord hw
    · simp [tag,hw]
  exact Or.inl r

#print axioms step_cover
#print axioms cover
#print axioms can_send
#print axioms ordered
end
end CycleSSSP.Appointments
