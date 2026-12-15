import RelayScreen
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CycleSSSP.RelayRace
open RelayScreen
noncomputable section
variable {V : Type} (E : Graph V) (Q : Labels V) (U d : V → ℝ)

/-- Only improved rows have to transmit their final price. -/
structure Closed : Prop where
  old : ∀ x, d x ≤ U x
  seed : ∀ x z, Q x z → d x ≤ z
  send : ∀ x y w, E x y w → d x < U x → d y ≤ d x+w
  seen : ∀ x, d x < U x → Guard E Q U x (d x)

variable {E Q U d} {x : V} {z : ℝ}

theorem beats (h : Closed E Q U d) (p : Guard E Q U x z) : d x ≤ z := by
  induction p with
  | start s _ => exact h.seed _ _ s
  | @step u v t w r e _ ih =>
    have l : t < U u := by cases r <;> assumption
    linarith [h.send _ _ _ e (ih.trans_lt l)]

theorem result (h : Closed E Q U d) (v : V) :
    Least (fun x z => z = U x ∨ Guard E Q U x z) v (d v) := by
  constructor
  · rcases (h.old v).eq_or_lt with k|k
    · exact Or.inl k
    · exact Or.inr (h.seen _ k)
  · rintro a (rfl|p)
    · exact h.old _
    · exact beats h p

theorem independent {d' : V → ℝ} (h : Closed E Q U d) (k : Closed E Q U d') :
    d = d' := by
  funext v
  exact le_antisymm ((result h v).2 _ (result k v).1) ((result k v).2 _ (result h v).1)

theorem union_guard {R : Labels V} (p : Guard E (fun v c => Q v c ∨ R v c) U x z) :
    Guard E Q U x z ∨ Guard E R U x z := by
  induction p with
  | start s l => exact Or.imp (fun q => .start q l) (fun r => .start r l) s
  | step _ e l ih => exact Or.imp (fun p => .step p e l) (fun p => .step p e l) ih

/-- A new scan in the incremental solve requires a strict standalone win
against the previous prices. A rollback restores the old solution. -/
theorem marginal {R : Labels V} {d' : V → ℝ}
    (h : Closed E Q U d) (k : Closed E (fun v c => Q v c ∨ R v c) U d')
    (drop : d' x < d x) : Guard E R U x (d' x) ∧ d' x < U x := by
  have b := drop.trans_le (h.old x)
  rcases union_guard (k.seen _ b) with p|p
  · exact False.elim (drop.not_ge (beats h p))
  · exact ⟨p,b⟩

theorem add_group {R : Labels V} {d' : V → ℝ}
    (h : Closed E Q U d) (trial : Closed E R d d') :
    Closed E (fun v c => Q v c ∨ R v c) U d' := by
  constructor
  · exact fun v => (trial.old v).trans (h.old v)
  · rintro v t (p|p)
    · exact (trial.old v).trans (h.seed v t p)
    · exact trial.seed _ _ p
  · intro u v w e b
    rcases (trial.old u).eq_or_lt with eq|lt
    · apply (trial.old v).trans
      rw [eq]
      exact h.send _ _ _ e (eq ▸ b)
    · exact trial.send _ _ _ e lt
  · intro v b
    rcases (trial.old v).eq_or_lt with eq|lt
    · rw [eq]
      have p := h.seen v (eq ▸ b)
      clear b eq
      generalize d v = t at p ⊢
      induction p with
      | start s l => exact .start (Or.inl s) l
      | step _ e l ih => exact .step ih e l
    · have p := trial.seen v lt
      clear b lt
      generalize d' v = t at p ⊢
      induction p with
      | start s l => exact .start (Or.inr s) (l.trans_le (h.old _))
      | step _ e l ih => exact .step ih e (l.trans_le (h.old _))

inductive Race (scan lookup : ℕ) : ℕ → Prop
  | localWin : scan ≤ lookup → Race scan lookup scan
  | globalWin : lookup ≤ scan → Race scan lookup lookup

theorem race_cost {k : ℕ} (s l w : Fin k → ℕ) (traces : ∀ i, Race (s i) (l i) (w i)) :
    ∑ i, w i = ∑ i, min (s i) (l i) := by
  apply Finset.sum_congr rfl
  intro i _
  have step {a b c} (p : Race a b c) : c = min a b := by
    cases p with
    | localWin m => exact (min_eq_left m).symm
    | globalWin m => exact (min_eq_right m).symm
  exact step (traces i)

#print axioms beats
#print axioms result
#print axioms independent
#print axioms union_guard
#print axioms marginal
#print axioms add_group
#print axioms race_cost
end
end CycleSSSP.RelayRace
