import GrowthLocal

/-! For every term remove a set of coordinates, then choose which of
the two remaining factors to charge in the entrywise one-norm. -/
namespace GrowthLocal
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "γ" => (∑ t, weights A B C t)

variable (S : τ → Finset (ι × ι))

def rest (t : τ) (x : ι × ι) := if x ∈ S t then 0 else share A B C t x

def free (t : τ) (x : ι × ι) := if x ∈ S t then 0 else entry (A t) x

def loadAt (t : τ) (x : ι × ι) := if x ∈ S t then 0 else across (B t) (C t) x

omit [Fintype τ] in
theorem basic (t : τ) (x : ι × ι) :
    0 ≤ rest A B C S t x ∧ rest A B C S t x ≤ 1 ∧
    rest A B C S t x ≤ weights A B C t * free A S t x * loadAt B C S t x := by
  by_cases h : x ∈ S t
  · simp [rest,free,loadAt,h]
  simp only [rest,free,loadAt,ite_eq_right h]
  exact ⟨share_pos A B C t x,min_le_left _ _,min_le_right _ _⟩

include hid in
theorem residual : n^3 - (∑ t, (S t).card : ℝ) ≤ ∑ t, ∑ x, rest A B C S t x := by
  rw [sub_le_iff_le_add']
  refine (total A B C hid).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [show ((S t).card : ℝ) = ∑ x, if x ∈ S t then (1:ℝ) else 0 by simp,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ∈ S t
  · simp only [rest,ite_eq_left h,add_zero]
    exact min_le_left _ _
  · simp [rest,h]

omit [Fintype τ] in
theorem energy_free (t : τ) : ∑ x, free A S t x ^ 2 ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => ?_) (energy (A t))
  unfold free
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  · exact le_rfl

omit [Fintype τ] in
theorem energy_load (t : τ) : ∑ x, loadAt B C S t x ^ 2 ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => ?_) (joint (B t) (C t))
  unfold loadAt
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  · exact le_rfl

def tail (t : τ) := Real.sqrt (∑ x, free A S t x ^ 2) *
  Real.sqrt (∑ x, loadAt B C S t x ^ 2)

include hid in
theorem sparse : n^3 ≤ (∑ t, (S t).card : ℝ) + ∑ t, weights A B C t * tail A B C S t := by
  rw [← sub_le_iff_le_add']
  refine (residual A B C hid S).trans (sum_le_sum fun t _ => ?_)
  refine (sum_le_sum fun x _ => (basic A B C S t x).2.2).trans ?_
  simp only [mul_assoc, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weights_nonneg A B C t)
  unfold tail
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

#print axioms sparse

end
end GrowthLocal
