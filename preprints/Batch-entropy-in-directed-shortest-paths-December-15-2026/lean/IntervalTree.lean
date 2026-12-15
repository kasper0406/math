import CycleTree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace CycleSSSP.Interval
noncomputable section

def nextK (k : ℕ) := Nat.clog 2 (6*k*k)

theorem decreases {k : ℕ} (big : 11 ≤ k) : nextK k < k := by
  suffices nextK k ≤ k-1 by omega
  unfold nextK
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction k, big using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show k+1-1 = k-1+1 by omega, pow_succ]
    nlinarith

theorem halves {k : ℕ} (big : 32 ≤ k) : 2*nextK k ≤ k := by
  have bound (j : ℕ) (large : 16 ≤ j) : 6*(2*j+1)*(2*j+1) ≤ 2^j := by
    induction j, large using Nat.le_induction with
    | base => decide
    | succ j h ih =>
      rw [pow_succ]
      nlinarith
  suffices nextK k ≤ k/2 by omega
  unfold nextK
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have l : k ≤ 2*(k/2)+1 := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 6 l) l).trans (bound _ (by omega))

theorem shrink {h k : ℕ} (height : k ≤ 16*tower (h+1)) :
    nextK k ≤ 16*tower h := by
  unfold nextK
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rw [tower] at height
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 6 height) height
  have le : 11+tower h+tower h ≤ 16*tower h := by have := tower_pos h; omega
  refine a.trans (le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) le))
  rw [pow_add,pow_add]
  nlinarith

/-- U is an upper bound on the ceiling logarithm of each root span.
n is the sum of input sizes at the roots and c counts all descendants too. -/
inductive Tree : ℕ → ℕ → ℕ → Prop
  | empty (U) : Tree U 0 0
  | leaf {U n c} : Tree U n c → (m : ℕ) → Tree U (n+m) (c+m)
  | branch {U k n c m r t} (big : 11 ≤ k) (le : k ≤ U)
      (rest : Tree U n c) (child : Tree (nextK k) r t)
      (mass : k*r ≤ (k+1)*m) : Tree U (n+m) (c+m+t)

theorem short {U n c : ℕ} (f : Tree U n c) : c+n ≤ 2^(U+1)*n := by
  induction f with
  | empty => simp
  | @leaf U n c _ m ih =>
    have : 2 ≤ 2^(U+1) := Nat.le_self_pow (by omega) _
    nlinarith [Nat.mul_le_mul_right m this]
  | @branch U k n c m r t big le rest child mass ih jh =>
    have bound : r ≤ 2*m := by
      by_contra! h
      nlinarith
    have low : 2 ≤ 2^(nextK k+1) := Nat.le_self_pow (by omega) _
    have size : 2^(nextK k+1+1) ≤ 2^(U+1) :=
      Nat.pow_le_pow_right (by decide) (by have := decreases big; omega)
    rw [pow_succ _ (nextK k+1)] at size
    have a := Nat.mul_le_mul_left (2^(nextK k+1)-1) bound
    have b : (2^(nextK k+1)-1)+1 = 2^(nextK k+1) := by omega
    nlinarith [Nat.mul_le_mul_right m size,congrArg (· * r) b,congrArg (· * m) b]

def phi (u : ℕ) : ℝ := 2-2/(u:ℝ)

theorem pos_phi {u : ℕ} (h : 2 ≤ u) : 1 ≤ phi u := by
  have a : (2:ℝ) ≤ u := by exact_mod_cast h
  have b : (0:ℝ) < u := by linarith
  unfold phi
  field_simp
  linarith

theorem mono_phi {k U : ℕ} (p : 2 ≤ k) (le : k ≤ U) : phi k ≤ phi U := by
  have a : (2:ℝ) ≤ k := by exact_mod_cast p
  have b : (k:ℝ) ≤ U := by exact_mod_cast le
  have c : (0:ℝ) < k := by linarith
  have d : (0:ℝ) < U := by linarith
  unfold phi
  field_simp
  linarith

theorem pay {j k m r : ℕ} (pos : 2 ≤ j) (sh : 2*j ≤ k) (mass : k*r ≤ (k+1)*m) :
    phi j*r ≤ phi k*m := by
  have a : (2:ℝ) ≤ j := by exact_mod_cast pos
  have b : 2*(j:ℝ) ≤ k := by exact_mod_cast sh
  have c : (0:ℝ) < k := by linarith
  have d : (0:ℝ) < j := by linarith
  have h : (k:ℝ)*r ≤ (k+1)*m := by exact_mod_cast mass
  have t : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have j1 : 0 ≤ (j:ℝ)-1 := by linarith
  unfold phi
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h j1,mul_le_mul_of_nonneg_right b t]

theorem work {U n c : ℕ} (f : Tree U n c) (h : ℕ) (pos : 2 ≤ U) (size : U ≤ 16*tower h) :
    (c:ℝ) ≤ ((2:ℝ)^32+h)*phi U*n := by
  induction f generalizing h with
  | empty => simp
  | @leaf U n c _ m ih =>
    have p : 1 ≤ ((2:ℝ)^32+h)*phi U :=
      one_le_mul_of_one_le_of_one_le (by have := Nat.cast_nonneg (α := ℝ) h; linarith) (pos_phi pos)
    push_cast
    nlinarith [ih h pos size,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α := ℝ) m)]
  | @branch U k n c m r t big le rest child mass ih jh =>
    have a := ih h pos size
    have low : (m:ℝ) ≤ phi U*m :=
      (one_mul (m:ℝ)).symm.le.trans (mul_le_mul_of_nonneg_right (pos_phi pos) (Nat.cast_nonneg _))
    by_cases large : 32 ≤ k
    · cases h with
      | zero => rw [tower] at size; omega
      | succ h =>
        have p : 2 ≤ nextK k := by
          by_contra! h
          have j : Nat.clog 2 (6*k*k) ≤ 1 := by unfold nextK at h; omega
          rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at j
          nlinarith
        have b := jh h p (shrink (le.trans size))
        have d := (pay p (halves large) mass).trans
          (mul_le_mul_of_nonneg_right (mono_phi (by omega) le) (Nat.cast_nonneg _))
        have e : 0 ≤ (2:ℝ)^32+h := by have := Nat.cast_nonneg (α := ℝ) h; linarith
        push_cast at a ⊢
        nlinarith [mul_le_mul_of_nonneg_left d e]
    · have p : 2^(nextK k+1) ≤ 2^31 :=
        Nat.pow_le_pow_right (by decide) (by have := decreases big; omega)
      have bound : r ≤ 2*m := by by_contra! h; nlinarith
      have j : m+t ≤ 2^32*m := by
        have b := (short child).trans (Nat.mul_le_mul_right _ p)
        omega
      have l : (m:ℝ)+t ≤ (2:ℝ)^32*m := by exact_mod_cast j
      have d : 0 ≤ (h:ℝ)*m := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have e : 0 ≤ (2:ℝ)^32+h := by have := Nat.cast_nonneg (α := ℝ) h; linarith
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left low e]

theorem iterated {U n c N h : ℕ} (f : Tree U n c) (pos : 2 ≤ U)
    (start : U ≤ 2*N) (height : N ≤ tower h) :
    c ≤ 2*(2^32+h)*n := by
  have b := work f h pos (by omega)
  have p : phi U ≤ 2 := sub_le_self _ (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have l : 0 ≤ (2:ℝ)^32+h := by have := Nat.cast_nonneg (α := ℝ) h; linarith
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p l) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_comm _ (2:ℝ)] at t
  exact_mod_cast b.trans t

#print axioms decreases
#print axioms halves
#print axioms shrink
#print axioms short
#print axioms pos_phi
#print axioms mono_phi
#print axioms pay
#print axioms work
#print axioms iterated
end
end CycleSSSP.Interval
