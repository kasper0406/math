import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace GateBranch
open Finset

/-- A threshold is tracked at every vertex on each of n leaf paths.
The balance hypothesis counts each delayed child once per leaf below it. -/
structure Passage (n r : ℕ) where
  time : ℕ → Fin n → ℕ
  start : ∀ x, time 0 x = 0
  edge : ∀ i, i < r → ∀ x, time i x ≤ time (i+1) x ∧ time (i+1) x ≤ time i x+1
  balance : ∀ i, i < r →
    2*(∑ x, time i x)+n ≤ 2*(∑ x, time (i+1) x)

variable {n r k : ℕ}
theorem bounds (p : Passage n r) (i : ℕ) (u : i ≤ r) :
    (∀ x, p.time i x ≤ i) ∧ n*i ≤ 2*(∑ x, p.time i x) := by
  induction i with
  | zero => simp [p.start]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    constructor
    · intro x
      exact (p.edge i u x).2.trans (Nat.add_le_add_right (a x) 1)
    · rw [Nat.mul_succ]
      exact (Nat.add_le_add_right b n).trans (p.balance i u)

/-- In a static selection each step of the passage counts one record
when it uses a paid arc. -/
theorem fixed (p : Passage n r) (rows : Fin n → ℕ)
    (all : ∀ x, p.time r x+1 ≤ rows x) :
    n*r+2*n ≤ 2*(∑ x, rows x) := by
  have a := (bounds p r le_rfl).2
  have b := Finset.sum_le_sum (s := univ) (fun x _ => all x)
  rw [Finset.sum_add_distrib] at b
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at b
  omega

def live (p : Passage n r) (x : Fin n) : ℕ := if r < 4*p.time r x then 1 else 0

/-- At least a third of leaves receive this threshold inside the last
three quarters of its possible time window. -/
theorem third (p : Passage n r) (pos : 0 < r) : n ≤ 3*(∑ x, live p x) := by
  obtain ⟨a,b⟩ := bounds p r le_rfl
  have point (x : Fin n) : 4*p.time r x ≤ r+3*r*live p x := by
    have := a x
    unfold live
    split <;> simp only [mul_zero,mul_one] <;> omega
  have h := Finset.sum_le_sum (s := univ) (fun x _ => point x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [show 3*(∑ x, live p x)*r = 3*r*(∑ x, live p x) by ac_rfl]
  omega

/-- Distinct threshold windows inject into the recorded dates at each
leaf, even for independently chosen per-phase arc sets. -/
theorem distinct (s : Fin k → ℕ) (gap : ∀ i j, i < j → 4*s i ≤ s j)
    (p : ∀ i, Passage n (s i)) (x : Fin n) (dates : Finset ℕ)
    (seen : ∀ i, (p i).time (s i) x ∈ dates) :
    (∑ i, live (p i) x) ≤ dates.card := by
  let f (i : Fin k) := (p i).time (s i) x
  let good := univ.filter (fun i => s i < 4*f i)
  have shr : ∀ i j, i < j → j ∈ good → f i < f j := by
    intro i j ij q
    have a : f i ≤ s i := (bounds (p i) _ le_rfl).1 x
    have b : s j < 4*f j := (Finset.mem_filter.mp q).2
    have c := gap _ _ ij
    omega
  have inj : Set.InjOn f (↑good : Set (Fin k)) := by
    intro i a j b eq
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim ((shr i j l b).ne eq)
    · exact l
    · exact False.elim ((shr j i l a).ne eq.symm)
  have bound : good.card ≤ dates.card :=
    Finset.card_le_card_of_injOn f (fun i _ => seen i) inj
  simpa only [live,Finset.sum_boole,Nat.cast_id,good,f] using bound

theorem adaptive (s : Fin k → ℕ) (pos : ∀ i, 0 < s i)
    (gap : ∀ i j, i < j → 4*s i ≤ s j)
    (p : ∀ i, Passage n (s i)) (dates : Fin n → Finset ℕ)
    (seen : ∀ i x, (p i).time (s i) x ∈ dates x) :
    k*n ≤ 3*(∑ x, (dates x).card) := by
  have a := Finset.sum_le_sum (s := univ) (fun i _ => third (p i) (pos i))
  rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum,
      Finset.sum_comm] at a
  exact a.trans (Nat.mul_le_mul_left 3 (Finset.sum_le_sum
    (fun x _ => distinct s gap p x (dates x) (fun i => seen i x))))

#print axioms bounds
#print axioms fixed
#print axioms third
#print axioms distinct
#print axioms adaptive
end GateBranch
