import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CycleSSSP
open Nat

/-- Least tower index covering n is the iterated logarithm, base two. -/
def tower : ℕ → ℕ
  | 0 => 1
  | h+1 => 2^(tower h)

theorem tower_pos (h : ℕ) : 1 ≤ tower h := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.one_le_pow _ _ (by decide)

theorem shrink {h L : ℕ} (size : L ≤ 16*tower (h+1)) :
    2*Nat.clog 2 L ≤ 16*tower h := by
  have le : Nat.clog 2 L ≤ 4+tower h := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    exact size
  have := tower_pos h
  omega

/-- The nonrecursive charge here is the sum of input vertex and arc
counts. Siblings may have different spans. The child predicate carries
the bound on all of them. -/
inductive Forest : ℕ → ℕ → ℕ → Prop
  | nil (L) : Forest L 0 0
  | leaf {L n c} : Forest L n c → (m : ℕ) → Forest L (n+m) (c+m)
  | branch {L span n c m r t} (big : 16 < span) (le : span ≤ L)
      (rest : Forest L n c) (child : Forest (2*Nat.clog 2 span) r t)
      (mass : r ≤ 4*m) : Forest L (n+m) (c+m+t)

def factor : ℕ → ℕ
  | 0 => 1
  | h+1 => 1 + 4*factor h

theorem factor_small (h : ℕ) : factor h ≤ 2*4^h := by
  suffices exactSum : 3*factor h + 1 = 4*4^h by omega
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [factor,pow_succ]
    omega

theorem recursive_cost {L n c : ℕ} (f : Forest L n c) (h : ℕ) (size : L ≤ 16*tower h) :
    c ≤ factor h*n := by
  induction f generalizing h with
  | nil => simp
  | leaf _ m ih =>
    have p : 1 ≤ factor h := by cases h <;> simp [factor]
    rw [mul_add]
    exact Nat.add_le_add (ih h size) (by nlinarith)
  | @branch L span n c m r t big le rest child mass ih jh =>
    cases h with
    | zero => rw [tower] at size; omega
    | succ h =>
      have a := ih (h+1) size
      have b := jh h (shrink (le.trans size))
      rw [mul_add,factor]
      rw [factor] at a
      have d := Nat.mul_le_mul_left (factor h) mass
      nlinarith

theorem iterated_bound {L n c h N : ℕ} (f : Forest L n c)
    (start : L ≤ 2*N) (height : N ≤ tower h) :
    c ≤ 2 * 4^h * n :=
  (recursive_cost f h (by omega)).trans (Nat.mul_le_mul_right _ (factor_small h))

#print axioms shrink
#print axioms factor_small
#print axioms recursive_cost
#print axioms iterated_bound
end CycleSSSP
