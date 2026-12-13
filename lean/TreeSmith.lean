import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete parts of the two-ended first variation and the comparison of
leading log singular sums in Smith costs on trees. -/
namespace TreeSmith
open Finset
noncomputable section

/-- On the nonzero support of a rank-one matrix, the maximum slope is the sum
of the two one-sided maxima. The indices may themselves be k-subsets. -/
theorem rankOneMax {I J K : Type*} [Field K]
    (u : I → K) (v : J → K) (a : I → ℝ) (b : J → ℝ)
    (x y : ℝ)
    (hx : IsGreatest {r | ∃ i, u i ≠ 0 ∧ a i = r} x)
    (hy : IsGreatest {r | ∃ j, v j ≠ 0 ∧ b j = r} y) :
    IsGreatest {r | ∃ i j, u i * v j ≠ 0 ∧ a i + b j = r} (x+y) := by
  constructor
  · obtain ⟨i,hi,hi'⟩ := hx.1
    obtain ⟨j,hj,hj'⟩ := hy.1
    exact ⟨i,j,mul_ne_zero hi hj,by rw [hi',hj']⟩
  · rintro r ⟨i,j,h,rfl⟩
    exact add_le_add (hx.2 ⟨i,left_ne_zero_of_mul h,rfl⟩)
      (hy.2 ⟨j,right_ne_zero_of_mul h,rfl⟩)

/-- Summation by parts with a free terminal weight. -/
theorem byParts (n : ℕ) (b d : ℕ → ℝ) :
    ∑ i ∈ range n, b i * d i =
      b n * (∑ i ∈ range n, d i) +
      ∑ j ∈ range n, (b j - b (j+1)) * (∑ i ∈ range (j+1), d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ d, sum_range_succ (fun j =>
      (b j - b (j+1)) * (∑ i ∈ range (j+1), d i))]
    rw [sum_range_succ d]
    ring

/-- A partial-sum bound is needed only at strict drops of the coefficients. -/
theorem weightedNonneg (n : ℕ) (b d : ℕ → ℝ)
    (last : b n = 0)
    (decr : ∀ j < n, b (j+1) ≤ b j)
    (h : ∀ j < n, b (j+1) < b j → 0 ≤ ∑ i ∈ range (j+1), d i) :
    0 ≤ ∑ i ∈ range n, b i * d i := by
  rw [byParts, last, zero_mul, zero_add]
  apply sum_nonneg
  intro j hj
  have hn := mem_range.mp hj
  rcases (decr j hn).eq_or_lt with he|hl
  · rw [he, sub_self, zero_mul]
  · exact mul_nonneg (sub_nonneg.mpr hl.le) (h j hn hl)

/-- Joint, left and right slopes for each ordered log singular number.
At a strict weight gap it suffices to split the leading sum of slopes. -/
theorem splitSlope (n : ℕ) (b joint left right : ℕ → ℝ)
    (last : b n = 0)
    (decr : ∀ j < n, b (j+1) ≤ b j)
    (gap : ∀ j < n, b (j+1) < b j →
      (∑ i ∈ range (j+1), joint i) =
      (∑ i ∈ range (j+1), left i) + (∑ i ∈ range (j+1), right i)) :
    (∑ i ∈ range n, b i * joint i) =
      (∑ i ∈ range n, b i * left i) + (∑ i ∈ range n, b i * right i) := by
  rw [byParts n b joint, byParts n b left, byParts n b right, last]
  simp only [zero_mul,zero_add]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hn := mem_range.mp hj
  rcases (decr j hn).eq_or_lt with he|hl
  · rw [he,sub_self]
    ring
  · rw [gap j hn hl,mul_add]

#print axioms rankOneMax
#print axioms byParts
#print axioms weightedNonneg
#print axioms splitSlope
end
end TreeSmith
