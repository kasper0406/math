import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace RelayDepth

/-- A gap split by j+1 new positions leaves two exterior gaps and j
interior gaps. Both directions change at the pivots and inside, one
direction on either exterior. Extra writes are allowed. -/
inductive Gap (B : ℕ) : ℕ → ℕ → Prop
  | empty : Gap B 0 0
  | split {j l r x y n w : ℕ} (limit : j+1 ≤ B)
      (left : Gap B l x) (right : Gap B r y)
      (size cost : Fin j → ℕ) (middle : ∀ i, Gap B (size i) (cost i))
      (cover : n = j+1+l+r+∑ i, size i)
      (pay : 2*(j+1)+l+r+2*(∑ i, size i)+x+y+(∑ i, cost i) ≤ w) :
      Gap B n w

/-- Sum of the savings below the target depth in a full tree with B
slots per node, two unit edges and B-1 edges of cost two. -/
def credit (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => B
  | t+2 => B*(t+2)+2*credit B (t+1)+(B-1)*credit B t

theorem next (B t : ℕ) :
    credit B (t+1) = B*(t+1)+2*credit B t+(B-1)*credit B (t-1) := by
  cases t <;> simp [credit]

/-- At every integral threshold, the total deficit of the weighted
depths is bounded by the full tree. -/
theorem bound {B n w : ℕ} (g : Gap B n w) (h : ℕ) :
    (h+2)*n ≤ w + credit B h := by
  induction g generalizing h with
  | empty => simp
  | @split j l r x y n w limit _ _ size cost _ cover pay ihL ihR ihM =>
    cases h with
    | zero =>
      have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ihM i 0)
      rw [← Finset.mul_sum,Finset.sum_add_distrib] at s
      have a := ihL 0
      have b := ihR 0
      simp only [credit,Finset.sum_const_zero,Nat.add_zero,zero_add] at s a b ⊢
      omega
    | succ t =>
      have a := ihL t
      have b := ihR t
      have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ihM i (t-1))
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at s
      have m := Nat.mul_le_mul_right (credit B (t-1)) (show j ≤ B-1 by omega)
      have p := Nat.mul_le_mul_right (t+1) limit
      have e := Nat.mul_le_mul_right (∑ i, size i) (show t+3 ≤ t-1+2+2 by omega)
      rw [Nat.add_mul (t-1+2) 2] at e
      rw [next,cover,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      rw [Nat.mul_comm (j+1)] at p
      rw [show t.succ+2 = t+3 by omega]
      rw [show (t+3)*(j+1) = (t+1)*(j+1)+2*(j+1) from Nat.add_mul (t+1) 2 (j+1)]
      rw [show (t+3)*l = (t+2)*l+l from Nat.succ_mul (t+2) l,
          show (t+3)*r = (t+2)*r+r from Nat.succ_mul (t+2) r]
      omega

#print axioms next
#print axioms bound
end RelayDepth
