import RelayRace
namespace CycleSSSP.RelaySlot
open RelayScreen RelayRace
noncomputable section

variable {V : Type} (E : Graph V) (Q : Labels V) (U : V → ℝ)
  (d : V → ℕ → ℝ) (b : ℕ → ℝ) (N : ℕ)

def Drop (x : V) (i : ℕ) := d x (i+1) < d x i

/-- After cell i the label is the minimum of the old label and due proposals.
A covered offer need not appear in a later cell if a better price is present. -/
structure Trace : Prop where
  up : Monotone b
  first : ∀ x, d x 0 = U x
  down : ∀ x, Antitone (d x)
  cell : ∀ x i, i < N → Drop d x i → b i ≤ d x (i+1) ∧ d x (i+1) < b (i+1)
  origin : ∀ x i, i < N → Drop d x i → Q x (d x (i+1)) ∨
    ∃ y j w, j < i ∧ Drop d y j ∧ E y x w ∧ d x (i+1) = d y (j+1)+w
  initial : ∀ x z, Q x z → ∃ j, j ≤ N ∧ d x j ≤ z
  due : ∀ x y w i, i < N → Drop d x i → E x y w →
    ∃ j, j ≤ N ∧ d y j ≤ d x (i+1)+w

variable {E Q U d b N} {v : V} {i j : ℕ}

theorem unique (t : Trace E Q U d b N) (a : i < N) (c : j < N)
    (x : Drop d v i) (y : Drop d v j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · have H := (t.cell _ _ a x).2.trans_le (t.up l)
    exact False.elim (H.not_ge ((t.cell _ _ c y).1.trans (t.down v (Nat.succ_le_succ l.le))))
  · exact l
  · have H := (t.cell _ _ c y).2.trans_le (t.up l)
    exact False.elim (H.not_ge ((t.cell _ _ a x).1.trans (t.down v (Nat.succ_le_succ l.le))))

theorem paid (t : Trace E Q U d b N) (h : d v N < U v) :
    ∃ i, i < N ∧ Drop d v i ∧ d v N = d v (i+1) := by
  suffices ∀ m, d v m < U v → ∃ i, i < m ∧ Drop d v i ∧ d v m = d v (i+1) from this N h
  intro m
  induction m with
  | zero => simp [t.first]
  | succ m ih =>
    intro u
    rcases (t.down v (Nat.le_succ m)).eq_or_lt with k|k
    · obtain ⟨i,p,r,e⟩ := ih (k ▸ u)
      exact ⟨i,by omega,r,k.trans e⟩
    · exact ⟨m,by omega,k,rfl⟩

theorem witness (t : Trace E Q U d b N) (a : i < N) (x : Drop d v i) :
    Guard E Q U v (d v (i+1)) := by
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
    have u : d v (i+1) < U v :=
      (x.trans_le (t.down v (Nat.zero_le i))).trans_eq (t.first v)
    rcases t.origin v i a x with s|⟨y,j,w,l,p,e,k⟩
    · exact .start s u
    · rw [k] at u ⊢
      exact .step (ih j l (by omega) p) e u

theorem closed (t : Trace E Q U d b N) : Closed E Q U (fun v => d v N) := by
  constructor
  · exact fun v => (t.down v (Nat.zero_le N)).trans_eq (t.first v)
  · intro x z q
    obtain ⟨i,r,k⟩ := t.initial x z q
    exact (t.down x r).trans k
  · intro x y w e l
    obtain ⟨i,a,xp,h⟩ := paid t l
    obtain ⟨j,r,k⟩ := t.due _ _ _ i a xp e
    simpa only [h] using (t.down y r).trans k
  · intro v h
    obtain ⟨i,a,xp,k⟩ := paid t h
    exact k.symm ▸ witness t a xp

#print axioms unique
#print axioms paid
#print axioms witness
#print axioms closed
end
end CycleSSSP.RelaySlot
