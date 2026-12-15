import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Charges within a single batch of k vertices out of n. All logarithms
are expressed by powers of two. Heap validity, tree depth counts and the
construction of these traces are external. -/
namespace CycleSSSP.Profiles
variable {n k h d c s : ℕ}

/-- At depth i the marked nodes number at most both k and 2^i. -/
inductive Levels (k : ℕ) : ℕ → ℕ → Prop
  | start : Levels k 0 0
  | push {h c a} : Levels k h c → a ≤ k → a ≤ 2^h → Levels k (h+1) (c+a)

theorem split_depth (row : Levels k h c) (u : ℕ) :
    c+1 ≤ 2^u+(h-u)*k := by
  induction row with
  | start => simp [Nat.one_le_pow]
  | @push h c a prev ak ah ih =>
    by_cases b : h < u
    · have sparse (j z) (v : Levels k j z) : z+1 ≤ 2^j := by
        induction v with
        | start => simp
        | push _ _ l jh => rw [pow_succ]; omega
      have p := sparse h c prev
      have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ u by omega)
      rw [pow_succ] at q
      omega
    · rw [show h+1-u = (h-u)+1 by omega, Nat.add_mul]
      omega

/-- h is the number of levels including the leaves. d may be any
integer with n ≤ k 2^d. -/
theorem agenda_cost (row : Levels k h c) (pos : 1 ≤ k)
    (height : 2^h ≤ 4*n) (size : n ≤ k*2^d) :
    c ≤ (4+d)*k := by
  by_cases b : h ≤ d
  · have := split_depth row 0
    simp at this
    nlinarith
  · have m : 2^(h-d) ≤ 4*k := by
      apply Nat.le_of_mul_le_mul_right _ (by exact Nat.one_le_pow d 2 (by decide) : 0 < 2^d)
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
      nlinarith
    have := split_depth row (h-d)
    rw [show h-(h-d) = d by omega] at this
    nlinarith

/-- Each selected heap node contributes at most 2d+2 early children
outside the batch. Each later external child has a disjoint subtree
of size at least 2^d, by the Fibonacci heap rank invariant. -/
inductive Perimeter (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Perimeter d 0 0 0
  | add {k c s early late size} : Perimeter d k c s →
      early ≤ 2*d+2 → late*2^d ≤ size →
      Perimeter d (k+1) (c+early+late) (s+size)

theorem charge (f : Perimeter d k c s) : c*2^d ≤ (2*d+2)*k*2^d+s := by
  induction f with
  | nil => simp
  | @add k c s e l sz _ first last ih =>
    have p := Nat.mul_le_mul_right (2^d) first
    nlinarith

theorem boundary_cost (f : Perimeter d k c s) (disjoint : s ≤ n)
    (size : n ≤ k*2^d) : c ≤ (2*d+3)*k := by
  apply Nat.le_of_mul_le_mul_right _ (by exact Nat.one_le_pow d 2 (by decide) : 0 < 2^d)
  nlinarith [charge f]

/-- At most k selected roots or internal selected-child incidences
are needed in addition to the exposed boundary. -/
theorem total_charge {a : ℕ} (tree : Levels k h a) (pos : 1 ≤ k)
    (height : 2^h ≤ 4*n) (f : Perimeter d k c s)
    (disjoint : s ≤ n) (size : n ≤ k*2^d) :
    a+c+k ≤ (3*d+8)*k := by
  nlinarith [agenda_cost tree pos height size,boundary_cost f disjoint size]

#print axioms split_depth
#print axioms agenda_cost
#print axioms charge
#print axioms boundary_cost
#print axioms total_charge
end CycleSSSP.Profiles
