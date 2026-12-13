import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete error propagation for open-chain balancing.
The matrix inequalities enter through the hypotheses on real sequences. -/
namespace PathBalance
noncomputable section
open Finset

def weight (m i : ℕ) : ℝ := (i : ℝ) * ((m : ℝ) - i)

theorem weight_identity (m i : ℕ) :
    weight m i + weight m (i+2) = 2 * weight m (i+1) - 2 := by
  simp only [weight, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem weight_cap (m i : ℕ) : 4 * weight m i ≤ (m : ℝ)^2 := by
  unfold weight
  nlinarith [sq_nonneg ((m : ℝ) - 2 * i)]

/-- A convex sequence lies below the maximum of its endpoints. -/
theorem maximum (m : ℕ) (z : ℕ → ℝ) (left : z 0 ≤ 0) (right : z m ≤ 0)
    (conv : ∀ i, i+2 ≤ m → 2 * z (i+1) ≤ z i + z (i+2)) :
    ∀ i, i ≤ m → z i ≤ 0 := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (m+1)) z
    ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  have bound : ∀ i, i ≤ m → z i ≤ z k := fun i hi =>
    hmax i (mem_range.mpr (Nat.lt_succ_of_le hi))
  have descend : ∀ j, j ≤ m → z j = z k → z k ≤ 0 := by
    intro j
    induction j with
    | zero =>
      intro _ eq
      exact eq ▸ left
    | succ i ih =>
      intro hj eq
      rcases hj.eq_or_lt with he|hl
      · rw [he] at eq
        exact eq ▸ right
      have hh := conv i hl
      apply ih (Nat.le_of_succ_le hj)
      linarith [bound i (Nat.le_of_succ_le hj), bound (i+2) hl]
  exact fun i hi => (bound i hi).trans (descend k (Nat.le_of_lt_succ (mem_range.mp hk)) rfl)

/-- A bound on the local residual controls every bond, with a parabolic profile. -/
theorem residual (m : ℕ) (d : ℕ → ℝ) (ε : ℝ) (left : d 0 = 0) (right : d m = 0)
    (step : ∀ i, i+2 ≤ m → 2 * d (i+1) ≤ d i + d (i+2) + 2 * ε) :
    ∀ i, i ≤ m → d i ≤ ε * weight m i := by
  let z := fun i => d i - ε * weight m i
  have h : ∀ i, i+2 ≤ m → 2 * z (i+1) ≤ z i + z (i+2) := by
    intro i hi
    dsimp [z]
    linarith [step i hi, congrArg (fun x => ε*x) (weight_identity m i)]
  intro i hi
  exact sub_nonpos.mp (maximum m z (by simp [z, weight, left])
    (by simp [z, weight, right]) h i hi)

/-- A simultaneous inexact update in the parabolically weighted maximum norm. -/
theorem jacobi (m : ℕ) (d next : ℕ → ℝ) (b η : ℝ) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (prior : ∀ i, i ≤ m → d i ≤ b * weight m i)
    (step : ∀ i, i+2 ≤ m → 2 * next (i+1) ≤ d i + d (i+2) + 2 * η)
    (i : ℕ) (hi : i+2 ≤ m) :
    (m : ℝ)^2 * next (i+1) ≤
      (((m : ℝ)^2 - 4) * b + (m : ℝ)^2 * η) * weight m (i+1) := by
  have lo : 1 ≤ weight m (i+1) := by
    have hm : (i : ℝ) + 2 ≤ m := by exact_mod_cast hi
    simp only [weight, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have h : next (i+1) ≤ b * (weight m (i+1) - 1) + η := by
    linarith [step i hi, prior i (by omega), prior (i+2) hi,
      congrArg (fun x => b*x) (weight_identity m i)]
  have he := mul_le_mul_of_nonneg_left lo hη
  have hh := mul_le_mul_of_nonneg_left (weight_cap m (i+1)) hb
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left he (sq_nonneg (m : ℝ))]

#print axioms residual
#print axioms jacobi
end
end PathBalance
