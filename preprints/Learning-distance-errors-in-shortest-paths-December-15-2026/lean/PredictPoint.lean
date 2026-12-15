import PredictBase
import Mathlib.Data.Fintype.Card

namespace CycleSSSP.Prediction
noncomputable section
variable {V : Type} (E : Graph V) (P : Labels V)

/-- The whole publication history, before minimizing at each vertex.
Only offers made by genuine earlier publications can be sent. -/
inductive Broadcast : Labels V → Prop
  | start : Broadcast (fun _ _ => False)
  | send {F : Labels V} {x : V} {c : ℝ} : Broadcast F → Offer E P F x c →
      Broadcast (fun y z => F y z ∨ (y = x ∧ z = c))

variable {E P} {D F C : Labels V}

theorem reachable (run : Broadcast E P F) :
    ∀ x t, F x t → Walk E P x t := by
  induction run with
  | start => exact fun _ _ h => False.elim h
  | @send F x c _ o ih =>
    rintro y z (f|⟨rfl,rfl⟩)
    · exact ih _ _ f
    · rcases o with p|⟨v,t,w,f,e,rfl⟩
      · exact .start p
      · exact .step (ih _ _ f) e

/-- Keeping a single best publication per vertex preserves every minimum offer. -/
theorem least_same (sub : ∀ x t, D x t → F x t)
    (best : ∀ x t, F x t → Beats D x t) {x : V} {z : ℝ} :
    Least (Offer E P D) x z ↔ Least (Offer E P F) x z := by
  have up (v t) (h : Offer E P D v t) : Offer E P F v t := by
    rcases h with p|⟨u,c,w,d,e,rfl⟩
    · exact Or.inl p
    · exact Or.inr ⟨_,_,_,sub _ _ d,e,rfl⟩
  have down (v t) (h : Offer E P F v t) : Beats (Offer E P D) v t := by
    rcases h with p|⟨u,c,w,f,e,rfl⟩
    · exact ⟨t,Or.inl p,le_rfl⟩
    · obtain ⟨a,d,b⟩ := best _ _ f
      exact ⟨a+w,Or.inr ⟨_,_,_,d,e,rfl⟩,by linarith⟩
  constructor
  · intro l
    refine ⟨up _ _ l.1,?_⟩
    intro t h
    obtain ⟨a,d,b⟩ := down _ _ h
    exact (l.2 a d).trans b
  · intro l
    obtain ⟨a,d,b⟩ := down _ _ l.1
    exact ⟨(le_antisymm b (l.2 a (up _ _ d))) ▸ d,fun t o => l.2 _ (up _ _ o)⟩

theorem quiescent (run : Broadcast E P F)
    (out : ∀ x t, D x t ↔ Least F x t)
    (best : ∀ x t, F x t → Beats D x t)
    (quiet : ∀ x t, Least (Offer E P F) x t → C x t → Beats D x t) :
    Checked E P D C := by
  have sub (x z) (m : D x z) : F x z := ((out _ _).mp m).1
  constructor
  · exact fun _ _ h => reachable run _ _ (sub _ _ h)
  · intro x z t a b
    exact le_antisymm (((out _ _).mp a).2 t (sub _ _ b))
      (((out _ _).mp b).2 z (sub _ _ a))
  · exact fun _ _ h => quiet _ _ ((least_same sub best).mp h)

/-- Strict improvements on a fixed vertex cannot reuse the same offset. -/
theorem send_bound {q k : ℕ} (h : ℝ) (cost : Fin q → ℝ) (offset : Fin k → ℝ)
    (chosen : Fin q → Fin k) (declines : StrictAnti cost)
    (matchCost : ∀ i, cost i = h+offset (chosen i)) : q ≤ k := by
  have inj : Function.Injective chosen := by
    intro i j eq
    exact declines.injective (by rw [matchCost i,matchCost j,eq])
  simpa using Fintype.card_le_of_injective chosen inj

/-- The count of smaller offsets grows only at insertions. -/
inductive Cursor : ℕ → ℕ → ℕ → Prop
  | empty : Cursor 0 0 0
  | add {i s p} : Cursor i s p → Cursor (i+1) s (p+1)
  | skip {i s p} : Cursor i s p → Cursor (i+1) s p
  | retreat {i s p} : Cursor i s (p+1) → Cursor i (s+1) p

theorem cursor_cost {i s p : ℕ} (run : Cursor i s p) : s+p ≤ i := by
  induction run <;> omega

#print axioms reachable
#print axioms least_same
#print axioms quiescent
#print axioms send_bound
#print axioms cursor_cost
end
end CycleSSSP.Prediction
