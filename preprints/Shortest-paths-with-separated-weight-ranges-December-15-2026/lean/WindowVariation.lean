import WindowBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace WindowSSSP
open Finset
noncomputable section

/-- Each disjoint interval contains a point in [lo,hi]. -/
inductive Hits (lo hi p : ℝ) : ℝ → ℕ → Prop
  | nil (t : ℝ) : Hits lo hi p t 0
  | cons {t x y z : ℝ} {k : ℕ} (order : t ≤ x) (width : x+p ≤ y)
      (inside : x ≤ z ∧ z < y) (seen : lo ≤ z ∧ z ≤ hi)
      (tail : Hits lo hi p y k) : Hits lo hi p t (k+1)

variable {lo hi p a t : ℝ} {k : ℕ}
theorem hit_tail (h : Hits lo hi p t k) :
    k = 0 ∨ t + (k : ℝ)*p ≤ hi+p := by
  induction h with
  | nil => exact Or.inl rfl
  | cons order width inside seen _ ih =>
    right
    rw [Nat.cast_add,Nat.cast_one]
    rcases ih with rfl|b
    · rw [Nat.cast_zero]
      linarith [inside.1,seen.2]
    · linarith

theorem hit_bound (h : Hits lo hi p t k) (pos : 0 ≤ p) (ok : lo ≤ hi) :
    (k : ℝ)*p ≤ hi-lo+2*p := by
  cases h with
  | nil => rw [Nat.cast_zero]; linarith
  | cons order width inside seen tail =>
    rw [Nat.cast_add,Nat.cast_one]
    rcases hit_tail tail with rfl|b
    · rw [Nat.cast_zero]
      linarith
    · linarith [seen.1,inside.2]

/-- Endpoints, as opposed to windows, only lose one separation. -/
inductive Ends (lo hi p : ℝ) : ℝ → ℕ → Prop
  | nil (t : ℝ) : Ends lo hi p t 0
  | cons {t y : ℝ} {k : ℕ} (order : t+p ≤ y) (seen : lo ≤ y ∧ y ≤ hi)
      (tail : Ends lo hi p y k) : Ends lo hi p t (k+1)

theorem end_tail (h : Ends lo hi p t k) : k = 0 ∨ t+(k : ℝ)*p ≤ hi := by
  induction h with
  | nil => exact Or.inl rfl
  | cons order seen _ ih =>
    right
    rw [Nat.cast_add,Nat.cast_one]
    rcases ih with rfl|b
    · rw [Nat.cast_zero]; linarith [seen.2]
    · linarith

theorem few_returns (h : Ends (t-8*a) t p lo k) (pos : 0 < p)
    (gap : 2*a ≤ p) : k ≤ 5 := by
  cases h with
  | nil => omega
  | @cons _ y m order seen tail =>
    rcases end_tail tail with rfl|b
    · omega
    · by_contra! no
      have g : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      linarith [seen.1,mul_le_mul_of_nonneg_right g pos.le]

variable {I J : Type} [Fintype I] [Fintype J]

/-- The order on the tour can be any permutation, even several cycles.
Only the upward change has a local bound. -/
theorem variation (aa : 0 < a) (d : I → ℝ) (next : Equiv.Perm I)
    (jump : ∀ i, d (next i) ≤ d i + 8*a) :
    ∑ i, |d (next i) - d i| ≤ 16*a*(Fintype.card I : ℝ) := by
  have local_bound (i : I) : |d (next i) - d i| ≤ 16*a + d i - d (next i) := by
    rw [abs_le]
    constructor <;> linarith [jump i]
  have z := sum_le_sum (s := univ) (fun i _ => local_bound i)
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp next d,add_sub_cancel_right,
    sum_const,card_univ,nsmul_eq_mul,mul_comm] at z
  exact z

theorem block_cost (h : Hits lo hi p t k) (pos : 0 < p) (ok : lo ≤ hi)
    (aa : 0 < a) {len : ℕ} (short : (len : ℝ)*a ≤ 3*p) :
    (len : ℝ)*k*a ≤ 2*len*a+3*(hi-lo) := by
  have b := hit_bound h pos.le ok
  have c := mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg len) aa.le)
  have f := mul_le_mul_of_nonneg_right short (sub_nonneg.mpr ok)
  apply le_of_mul_le_mul_right _ pos
  linarith

theorem tour_cost (d : I → ℝ) (next : Equiv.Perm I)
    (jump : ∀ i, d (next i) ≤ d i + 8*a)
    (aa : 0 < a) (pos : 0 < p)
    (len count : J → ℕ) (low high start : J → ℝ)
    (hits : ∀ j, Hits (low j) (high j) p (start j) (count j))
    (ok : ∀ j, low j ≤ high j)
    (short : ∀ j, (len j : ℝ)*a ≤ 3*p)
    (partition : ∑ j, (len j : ℝ) = Fintype.card I)
    (osc : ∑ j, (high j-low j) ≤ ∑ i, |d (next i) - d i|) :
    ∑ j, (len j : ℝ)*count j ≤ 50*(Fintype.card I : ℝ) := by
  have z := sum_le_sum (s := univ)
    (fun j _ => block_cost (hits j) pos (ok j) aa (short j))
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,partition] at z
  apply le_of_mul_le_mul_right _ aa
  linarith [osc.trans (variation aa d next jump)]

#print axioms hit_bound
#print axioms few_returns
#print axioms variation
#print axioms block_cost
#print axioms tour_cost
end
end WindowSSSP
