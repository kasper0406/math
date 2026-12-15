import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace RelayGaps

/-- Each nonempty gap contains a first batch, on r positions. Child sizes
sum to the number of unchosen positions. Scans are lower bounds. -/
inductive Tree (B : ℕ) : ℕ → ℕ → Prop
  | empty : Tree B 0 0
  | split {r n scans : ℕ} (size : 0 < r) (cap : r ≤ B)
      (child cost : Fin (r+1) → ℕ)
      (children : ∀ i, Tree B (child i) (cost i))
      (cover : ∑ i, (child i+1) = n+1)
      (pay : n + ∑ i, cost i ≤ scans) : Tree B n scans

variable {B n scans : ℕ}

theorem levels (tree : Tree B n scans) (h : ℕ) :
    h*(n+1) ≤ scans + h*((B+1)^h) := by
  induction tree generalizing h with
  | empty =>
    have p : 1 ≤ (B+1)^h := Nat.one_le_pow h _ (by omega)
    simpa using Nat.mul_le_mul_left h p
  | @split r n scans _ cap child cost _ cover pay ih =>
    cases h with
    | zero => simp
    | succ k =>
      have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i k)
      rw [← Finset.mul_sum,cover,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at a
      have b := Nat.mul_le_mul_right (k*((B+1)^k)) (Nat.add_le_add_right cap 1)
      rw [show (B+1)*(k*(B+1)^k) = k*(B+1)^(k+1) by rw [pow_succ]; ac_rfl] at b
      have p : 1 ≤ (B+1)^(k+1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.succ_mul,Nat.succ_mul]
      omega

theorem lower (tree : Tree B n scans) (h : ℕ) (fits : 2*(B+1)^h ≤ n+1) :
    h*(n+1) ≤ 2*scans := by
  have p := levels tree h
  have q := Nat.mul_le_mul_left h fits
  rw [show h*(2*(B+1)^h) = 2*(h*(B+1)^h) by ac_rfl] at q
  omega

/-- A new launch inside a previously empty gap beats every old launch in
the same direction, even with arbitrary offsets in the first unit cell. -/
theorem shorter (old new_ : ℕ) (a b : ℕ) (k : ℕ) (cost : new_ < old)
    (small : a < k) : new_*k+a < old*k+b := by
  have p := Nat.mul_le_mul_right k cost
  rw [Nat.succ_mul] at p
  omega

#print axioms levels
#print axioms lower
#print axioms shorter
end RelayGaps
