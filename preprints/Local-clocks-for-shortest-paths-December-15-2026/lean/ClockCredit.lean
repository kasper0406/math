import ClockBound
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AlarmSSSP
open Finset
noncomputable section

/-- A waiting record carries a key and the width and deadline of its level. -/
structure Record where
  band : Band
  key : ℝ
  pos : 0 < band.width
  lower : band.due + 2*band.width < key
  upper : key ≤ band.due + 11*band.width

theorem quota_exists (x : Record) :
    ∃ k : ℕ, 2*x.key ≤ 2*x.band.due+(k : ℝ)*x.band.width :=
  ⟨22, by norm_num; linarith [x.upper]⟩

def quota (x : Record) := Nat.find (quota_exists x)

theorem quota_bound (x : Record) : 5 ≤ quota x ∧ quota x ≤ 22 := by
  have cap : quota x ≤ 22 := Nat.find_min' (quota_exists x) (by norm_num; linarith [x.upper])
  have lower := Nat.find_spec (quota_exists x)
  change 2*x.key ≤ 2*x.band.due+(quota x : ℝ)*x.band.width at lower
  refine ⟨?_,cap⟩
  by_contra! h
  have z : (quota x : ℝ) ≤ 4 := by exact_mod_cast (show quota x ≤ 4 by omega)
  linarith [mul_le_mul_of_nonneg_right z x.pos.le,x.lower]

theorem inspect (x y : Record) (k : ℕ) (small : k ≤ 1) (same : x.band.width = y.band.width)
    (key : y.key ≤ x.key) (paid : 2*x.band.due+(k : ℝ)*x.band.width ≤ 2*y.band.due) :
    k + quota y ≤ quota x := by
  have lo := (quota_bound x).1
  have before := Nat.find_spec (quota_exists x)
  change 2*x.key ≤ 2*x.band.due+(quota x : ℝ)*x.band.width at before
  have after : quota y ≤ quota x - k := by
    apply Nat.find_min' (quota_exists y)
    rw [Nat.cast_sub (show k ≤ quota x by omega),← same,sub_mul]
    linarith
  omega

/-- Rank zero has finished, occupied heights are 1 to span+1.
An unseen vertex starts at span+2. -/
inductive Ticket where
  | waiting (height : ℕ) (x : Record)
  | fresh (span : ℕ)
  | done

def rank : Ticket → ℕ
  | .waiting h _ => h+1
  | .fresh r => r+2
  | .done => 0

def extra : Ticket → ℕ
  | .waiting _ x => quota x
  | _ => 0

def fuel (t : Ticket) := 24*rank t + extra t

theorem extra_le (a : Ticket) : extra a ≤ 22 := by
  cases a with
  | waiting _ x => exact (quota_bound x).2
  | _ => simp [extra]

inductive Charge : Ticket → ℕ → Ticket → Prop
  | idle (a : Ticket) : Charge a 0 a
  | lower {a b k} (step : rank b < rank a) (once : k ≤ 1) : Charge a k b
  | stay {i x y} {k : ℕ} (once : k ≤ 1) (same : x.band.width = y.band.width)
      (key : y.key ≤ x.key) (paid : 2*x.band.due+(k : ℝ)*x.band.width ≤ 2*y.band.due) :
      Charge (.waiting i x) k (.waiting i y)

def fee (a : Ticket) (k : ℕ) (b : Ticket) := k + (rank a - rank b)

theorem spend {a b : Ticket} {k : ℕ} (st : Charge a k b) :
    fee a k b + fuel b ≤ fuel a := by
  cases st with
  | idle a => simp [fee]
  | lower step once =>
    have := extra_le b
    unfold fee fuel
    omega
  | @stay i x y k once same key paid =>
    have := inspect x y k once same key paid
    simp only [fee,fuel,rank,extra]
    omega

variable {V : Type} [Fintype V]
inductive Trace : (V → Ticket) → ℕ → (V → Ticket) → Prop
  | nil (s) : Trace s 0 s
  | cons {s t u : V → Ticket} {k : V → ℕ} {n}
      (tick : ∀ v, Charge (s v) (k v) (t v)) (tail : Trace t n u) :
      Trace s ((∑ v, fee (s v) (k v) (t v)) + n) u

theorem account {s t : V → Ticket} {n : ℕ} (trace : Trace s n t) :
    n + (∑ v, fuel (t v)) ≤ ∑ v, fuel (s v) := by
  induction trace with
  | nil => simp
  | @cons s t u k n tick tail ih =>
    have le := sum_le_sum (s := univ) (fun v _ => spend (tick v))
    rw [sum_add_distrib] at le
    omega

theorem work_limit (r : V → ℕ) {t : V → Ticket} {n : ℕ}
    (trace : Trace (fun v => .fresh (r v)) n t) :
    n ≤ 24 * ((∑ v, r v) + 2 * Fintype.card V) := by
  have e := (Nat.le_add_right n _).trans (account trace)
  simpa only [fuel,rank,extra,Nat.add_zero,← mul_sum,sum_add_distrib,sum_const,
    card_univ,smul_eq_mul,Nat.mul_comm (Fintype.card V) 2] using e

#print axioms quota_bound
#print axioms inspect
#print axioms spend
#print axioms account
#print axioms work_limit
end
end AlarmSSSP
