import CycleBase
namespace CycleSSSP
noncomputable section
variable {V : Type} (E : Graph V) (D : Labels V) (a : ℝ)

/-- The numerical offer can go up by twice the unit cost on a walk,
or it can be replaced by a smaller raw offer. -/
inductive Carry : V → ℝ → Prop
  | start {x z} : D x z → Carry x z
  | step {u v w z} : Carry u z → E u v w → Carry v (z+2*a)
  | relax {x z t} : Carry x z → D x t → Carry x (min t z)
  | slack {x z t} : Carry x z → z ≤ t → Carry x t

variable {E D a} {P Q : Labels V} {H : V → Prop} {B : ℝ}
    {v : V} {c : ℝ}

theorem carry_upper (d : Solves (Stop E H) P B D)
    (bound : ∀ x y w, E x y w → w ≤ 2*a) (r : Carry E D a v c) :
    Upper E P v c := by
  induction r with
  | start m => exact ⟨_,unstop (d.attains _ _ m).1,le_rfl⟩
  | step _ e ih =>
    obtain ⟨z,w,b⟩ := ih
    exact ⟨_,.step w e,by linarith [bound _ _ _ e]⟩
  | @relax x z t _ m ih =>
    rcases le_total t z with h|h
    · rw [min_eq_left h]
      exact ⟨_,unstop (d.attains _ _ m).1,le_rfl⟩
    · rw [min_eq_right h]
      exact ih
  | slack _ le ih =>
    obtain ⟨z,w,b⟩ := ih
    exact ⟨z,w,b.trans le⟩

theorem make_sweep (d : Solves (Stop E H) P B D)
    (bound : ∀ x y w, E x y w → w ≤ 2*a)
    (record : ∀ x z, Q x z → Carry E D a x z)
    (placed : ∀ x z, H x → D x z → ∃ t, Q x (min z t)) :
    Sweep E P H D Q := by
  refine ⟨fun x z m => carry_upper d bound (record _ _ m),?_⟩
  intro x z h m
  obtain ⟨t,q⟩ := placed _ _ h m
  exact ⟨_,q,min_le_left _ _⟩

/-- Clip at the index of the last cell, including all larger values there. -/
def Slot (A b : ℝ) (N j : ℕ) (x : ℝ) :=
  j ≤ N ∧ A+(j : ℝ)*b ≤ x ∧ (j < N → x < A+((j : ℝ)+1)*b)

theorem forward {A b x y : ℝ} {N i j : ℕ}
    (pos : 0 < b) (fromSlot : Slot A b N i x) (toSlot : Slot A b N j y)
    (rise : y ≤ x+2*b) : j ≤ i+2 := by
  by_contra! h
  have p := fromSlot.2.2 (by have := toSlot.1; omega)
  have le : (i : ℝ)+3 ≤ j := by exact_mod_cast (show i+3 ≤ j by omega)
  linarith [toSlot.2.1,mul_le_mul_of_nonneg_right le pos.le]

/-- Every cycle starts at a global minimum for that cycle. -/
inductive Moves (start : ℕ) : ℕ → ℕ → ℕ → Prop
  | init : Moves start start 0 0
  | step {i j cost steps} : Moves start i cost steps → start ≤ j → j ≤ i+2 →
      Moves start j (cost+(j-i)+(i-j)) (steps+1)

theorem shift_bound {start j cost steps : ℕ} (m : Moves start j cost steps) :
    cost + (j-start) ≤ 4*steps ∧ start ≤ j := by
  induction m with
  | init => omega
  | step _ _ _ ih => omega

#print axioms carry_upper
#print axioms make_sweep
#print axioms forward
#print axioms shift_bound
end
end CycleSSSP
