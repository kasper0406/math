import ProfileBatch
import IntervalEstimate
import IntervalTree

namespace CycleSSSP.Profiles
open CycleSSSP.Interval
noncomputable section
variable {V : Type} {E : Graph V} {P : Labels V} {B z : ℝ} {v : V}

/-- Adding B as a start everywhere realizes the strict cutoff by
ordinary shortest distances followed by dropping all values at B. -/
def Clip (P : Labels V) (B : ℝ) (x : V) (c : ℝ) := P x c ∨ c = B

theorem clip_walk (w : Walk E P v z) (B : ℝ) : Walk E (Clip P B) v z := by
  induction w with
  | start s => exact .start (Or.inl s)
  | step _ e ih => exact .step ih e

theorem unclip (nn : Nonneg E) (w : Walk E (Clip P B) v z) (b : z < B) : Walk E P v z := by
  induction w with
  | start s => exact .start (s.resolve_right (ne_of_lt b))
  | step _ e ih => exact .step (ih (by linarith [nn _ _ _ e])) e

theorem clipped (nn : Nonneg E) :
    (Optimal E (Clip P B) v z ∧ z < B) ↔ Best E P B v z := by
  constructor
  · rintro ⟨⟨w,j⟩,b⟩
    exact ⟨unclip nn w b,b,fun _ m => j _ (clip_walk m _)⟩
  · rintro ⟨w,b,j⟩
    refine ⟨⟨clip_walk w _,?_⟩,b⟩
    intro t m
    by_cases h : t < B
    · exact j t (unclip nn m h)
    · linarith

theorem capped_error {l : V → ℝ} {e : ℝ} (nn : Nonneg E) (pos : 0 ≤ e)
    (est : Interval.Estimate E P B e l) (d : Optimal E (Clip P B) v z) :
    l v ≤ z ∧ z ≤ l v+e := by
  have b : z ≤ B := d.2 B (.start (Or.inr rfl))
  constructor
  · rcases b.eq_or_lt with h|h
    · exact (est.cap _).trans h.ge
    · exact Interval.feasible est (unclip nn d.1 h)
  · by_cases s : l v < B
    · obtain ⟨t,m,j⟩ := est.witness _ s
      exact (d.2 _ (clip_walk m _)).trans j
    · linarith

def lg (u : ℕ) := max 1 (Nat.clog 2 u)

theorem iter_step {k u : ℕ} (size : k ≤ 16*u) : nextK k ≤ 16*lg u := by
  have p : 1 ≤ lg u := le_max_left _ _
  have bound : u ≤ 2^lg u := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)
  have a : k ≤ 16*2^lg u := by omega
  unfold nextK
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have l : 11+lg u+lg u ≤ 16*lg u := by omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 6 a) a).trans
    (le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) l))
  rw [pow_add,pow_add]
  nlinarith

theorem batch_bits {k u : ℕ} (size : k ≤ 16*u) :
    Nat.clog 2 (5*k+1) ≤ 7+lg u := by
  have bound : u ≤ 2^lg u := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)
  have := Nat.one_le_pow (lg u) 2 (by decide)
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
  omega

/-- Count a frontier until reaching the constant-size tail of each path.
Apply once with input incidence mass and once with vertex counts. -/
inductive Frontier : ℕ → ℕ → ℕ → Prop
  | empty (U) : Frontier U 0 0
  | stop {U n c} : Frontier U n c → (m : ℕ) → Frontier U (n+m) (c+m)
  | step {U k n c m r t} (big : 32 ≤ k) (le : k ≤ U)
      (rest : Frontier U n c) (child : Frontier (nextK k) r t)
      (mass : k*r ≤ (k+2)*m) : Frontier U (n+m) (c+t)

theorem step_cost {k r m : ℕ} (big : 32 ≤ k) (mass : k*r ≤ (k+2)*m) :
    phi (nextK k/2)*r ≤ phi (k/2)*m := by
  have pos : 4 ≤ nextK k := by
    by_contra! h
    have j : Nat.clog 2 (6*k*k) ≤ 3 := by unfold nextK at h; omega
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at j
    nlinarith
  have le := halves big
  apply pay (by omega) (by omega)
  have lo : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  by_cases sm : r ≤ m
  · exact Nat.mul_le_mul (by omega) sm
  · rcases lo with h|h <;> rw [h] at mass <;> nlinarith

theorem profile_cost {U n c : ℕ} (tree : Frontier U n c) (pos : 4 ≤ U) :
    (c:ℝ) ≤ phi (U/2)*n := by
  induction tree with
  | empty => simp
  | @stop U n c prev m ih =>
    push_cast
    nlinarith [ih pos,mul_le_mul_of_nonneg_right (pos_phi (show 2 ≤ U/2 by omega))
      (Nat.cast_nonneg (α := ℝ) m)]
  | @step U k n c m r t big le rest child mass ih jh =>
    have p : 4 ≤ nextK k := by
      by_contra! h
      have j : Nat.clog 2 (6*k*k) ≤ 3 := by unfold nextK at h; omega
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at j
      nlinarith
    have a := (jh p).trans (step_cost big mass)
    have b := mono_phi (show 2 ≤ k/2 by omega) (show k/2 ≤ U/2 by omega)
    push_cast
    nlinarith [ih pos,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) m)]

theorem frontier_cost {U n c : ℕ} (tree : Frontier U n c) (pos : 4 ≤ U) : c ≤ 2*n := by
  have b := profile_cost tree pos
  have p : phi (U/2) ≤ 2 := sub_le_self _ (div_nonneg (by linarith) (Nat.cast_nonneg _))
  exact_mod_cast b.trans (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α := ℝ) n))

#print axioms clip_walk
#print axioms unclip
#print axioms clipped
#print axioms capped_error
#print axioms iter_step
#print axioms batch_bits
#print axioms step_cost
#print axioms profile_cost
#print axioms frontier_cost
end
end CycleSSSP.Profiles
