import CycleBase

namespace CycleSSSP.GateSteps
noncomputable section

variable {V : Type} (E : Graph V) (P : Labels V)
    (fee : V → V → ℝ → ℝ → ℕ)

/-- The last argument of fee is the price at the head. -/
inductive Route : V → ℝ → ℕ → Prop
  | start {x z} : P x z → Route x z 0
  | more {u v z w j} : Route u z j → E u v w →
      Route v (z+w) (j + fee u v w (z+w))

structure Ledger (d : ℕ → V → ℝ) : Prop where
  cheaper : ∀ u v w a b, a ≤ b → fee u v w a ≤ fee u v w b
  seed : ∀ v z, P v z → d 0 v ≤ z
  down : ∀ v j k, j ≤ k → d k v ≤ d j v
  edge : ∀ u v w j, E u v w →
    d (j + fee u v w (d j u+w)) v ≤ d j u+w
  seen : ∀ v j, ∃ k, k ≤ j ∧ Route E P fee v (d j v) k

variable {E P fee} {d : ℕ → V → ℝ} {x y : V} {z : ℝ} {j : ℕ}

theorem projection (p : Route E P fee x z j) : Walk E P x z := by
  induction p with
  | start s => exact .start s
  | more _ e h => exact .step h e

theorem transfer (a : Ledger E P fee d) (p : Route E P fee x z j) :
    d j x ≤ z := by
  induction p with
  | start s => exact a.seed _ _ s
  | @more u v t w i _ e h =>
    have l := a.cheaper u v w (d i u+w) (t+w) (by linarith)
    exact (a.down v _ _ (Nat.add_le_add_left l i)).trans
      ((a.edge u v w i e).trans (by linarith))

theorem optimum (a : Ledger E P fee d) (k : ℕ) :
    d k x ≤ z ↔ ∃ t i, t ≤ z ∧ i ≤ k ∧ Route E P fee x t i := by
  constructor
  · intro l
    obtain ⟨i,p,q⟩ := a.seen x k
    exact ⟨_,i,l,p,q⟩
  · rintro ⟨t,i,l,p,q⟩
    exact (a.down x i k p).trans ((transfer a q).trans l)

/-- A scan of each changed source is enough to get the edge inequality
using its last scan. The extra charge can be zero or one. -/
theorem reuse (a : Ledger E P fee d) (w : ℝ) {k : ℕ}
    (l : j ≤ k) (same : d k x = d j x) (e : E x y w) :
    d (k+fee x y w (d k x+w)) y ≤ d k x+w := by
  rw [same]
  exact (a.down y _ _ (Nat.add_le_add_right l _)).trans (a.edge _ _ _ _ e)

theorem stopped (a : Ledger E P fee d)
    (unit : ∀ u v w z, fee u v w z ≤ 1) (fixed : ∀ v, d (j+1) v = d j v)
    (p : Walk E P x z) : d j x ≤ z := by
  induction p with
  | start s => exact (a.down _ _ _ (Nat.zero_le _)).trans (a.seed _ _ s)
  | @step u v t w _ e ih =>
    have v1 := (a.down v _ (j+1) (Nat.add_le_add_left (unit u v w (d j u+w)) j)).trans
      (a.edge u v w j e)
    rw [fixed] at v1
    linarith

theorem stable (a : Ledger E P fee d)
    (unit : ∀ u v w z, fee u v w z ≤ 1) (fixed : ∀ v, d (j+1) v = d j v)
    (v : V) (k : ℕ) (l : j ≤ k) : d k v = d j v := by
  obtain ⟨_,_,p⟩ := a.seen v k
  exact le_antisymm (a.down _ _ _ l) (stopped a unit fixed (projection p))

#print axioms projection
#print axioms transfer
#print axioms optimum
#print axioms reuse
#print axioms stopped
#print axioms stable
end
end CycleSSSP.GateSteps
