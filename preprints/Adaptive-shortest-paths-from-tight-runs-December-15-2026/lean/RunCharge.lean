import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CycleSSSP.Runs

/-- An elementary coding inequality. No analytic logarithms required. -/
theorem one_charge {n L d k a : ℕ} (size : n ≤ L*2^d)
    (minimal : ∀ b : ℕ, b < a → k*2^b < n) (j : ℕ) :
    (k*(a+1))*2^j ≤ (k*(d+1)+k*j)*2^j+L := by
  by_cases h : a ≤ d+j
  · have t : k*(a+1) ≤ k*(d+1)+k*j := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left k (by omega)
    exact (Nat.mul_le_mul_right _ t).trans (Nat.le_add_right _ _)
  · obtain ⟨s,e⟩ : ∃ s : ℕ, a = d+j+s+1 := ⟨a-(d+j+1),by omega⟩
    have low := (minimal (d+j+s) (by omega)).le.trans size
    have p : k*2^j*2^s ≤ L := by
      apply Nat.le_of_mul_le_mul_right _ (by exact Nat.one_le_pow _ _ (by decide) : 0 < 2^d)
      rw [pow_add,pow_add] at low
      convert low using 1
      ring
    have q := (Nat.mul_le_mul_left (k*2^j)
      (show s+1 ≤ 2^s from Nat.lt_two_pow_self)).trans p
    rw [e]
    calc
      _ = (k*(d+1)+k*j)*2^j + k*2^j*(s+1) := by ring
      _ ≤ _ := Nat.add_le_add_left q _

/-- Build one tight run in forward order. j counts trials still to come,
l is the accepted count so far, m the accepted mass, and z the proxy
charge. A trial accepting less work than its budget must be last. -/
inductive Trials (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start (j : ℕ) : Trials n j 0 0 0
  | add {j l m z k a w b : ℕ} : Trials n (j+1) l m z →
      1 ≤ a → k ≤ l+1 → (j ≠ 0 → k = a ∧ l+1 ≤ w) →
      (∀ i : ℕ, i < b → k*2^i < n) →
      Trials n j (l+a) (m+w) (z+k*(b+1))

theorem trial_bound {n L d j l m z : ℕ} (size : n ≤ L*2^d)
    (run : Trials n j l m z) :
    z*2^j ≤ ((if j = 0 then 2*l else l)*(d+1)+m+l*j+(if j = 0 then l else 0))*2^j + 2*L := by
  induction run with
  | start => simp
  | @add j l m z k a w b prev pos cap fill minimal ih =>
    simp only [Nat.succ_ne_zero, ite_false,pow_succ] at ih
    have step := one_charge size minimal j
    have prevBound : z*2^j ≤ (l*(d+1)+m+l*(j+1))*2^j+L := by
      nlinarith
    rw [Nat.add_mul]
    refine (Nat.add_le_add prevBound step).trans ?_
    have room :
        l*(d+1)+m+l*(j+1)+(k*(d+1)+k*j) ≤
          (if j=0 then 2*(l+a) else l+a)*(d+1)+(m+w)+(l+a)*j+(if j=0 then l+a else 0) := by
      by_cases last : j = 0
      · subst j
        simp
        nlinarith [Nat.mul_le_mul_right (d+1) (show l+k ≤ 2*(l+a) by omega)]
      · obtain ⟨eq,le⟩ := fill last
        simp only [last,ite_false,eq]
        nlinarith
    have t := Nat.mul_le_mul_right (2^j) room
    rw [Nat.add_mul] at t
    omega

theorem entropy_charge {n L d m z : ℕ} (size : n ≤ L*2^d)
    (run : Trials n 0 L m z) :
    z ≤ 2*L*(d+1)+m+L+2*L := by
  simpa using trial_bound size run

#print axioms one_charge
#print axioms trial_bound
#print axioms entropy_charge
end CycleSSSP.Runs
