import SmithPivot
import SmithPrefix
import SmithMax
import Mathlib.Data.Fin.Tuple.Sort

/-! Permuting the internal coordinates in Smith presentations. -/
namespace SmithReductionSort
open Matrix
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} (v : Valuation K ℝ≥0)

theorem sort_diagonal (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (A : Matrix (Fin n) (Fin n) v.valuationSubring) (d : Fin n → K)
    (B : Matrix (Fin n) (Fin n) v.valuationSubring)
    (hA : ∃ L, L * A = 1) (hB : ∃ H, B * H = 1)
    (hM : M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype) :
    ∃ (d' : Fin n → K) (A' B' : Matrix (Fin n) (Fin n) v.valuationSubring),
      (∀ i, d' i ≠ 0) ∧ Antitone (fun i => v (d' i)) ∧ (∃ L, L * A' = 1) ∧
      (∃ H, B' * H = 1) ∧
      M = A'.map v.valuationSubring.subtype * diagonal d' * B'.map v.valuationSubring.subtype := by
  let f := fun i => OrderDual.toDual (v (d i))
  let e := Tuple.sort f
  have hd : ∀ i, d i ≠ 0 := by
    rw [hM,det_mul,det_mul,det_diagonal] at hm
    have hu := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
    exact fun i => Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ _)
  obtain ⟨L,hL⟩ := hA
  obtain ⟨H,hH⟩ := hB
  refine ⟨d ∘ e, A.submatrix id e, B.submatrix e id, fun i => hd (e i), ?_,
    ⟨L.submatrix e id, ?_⟩, ⟨H.submatrix id e, ?_⟩, ?_⟩
  · exact Tuple.monotone_sort f
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hL, submatrix_one_equiv]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hH, submatrix_one_equiv]
  · rw [← submatrix_diagonal_equiv]
    change M = (A.map v.valuationSubring.subtype).submatrix id e *
      (diagonal d).submatrix e e * (B.map v.valuationSubring.subtype).submatrix e id
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, hM]

#print axioms sort_diagonal

/-- Every nonsingular square matrix admits a sorted Smith presentation
over its own valued field, even when the value group is not discrete. -/
theorem exists_sorted (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0) :
    ∃ (d : Fin n → K) (A B : Matrix (Fin n) (Fin n) v.valuationSubring),
      (∀ i, d i ≠ 0) ∧ Antitone (fun i => v (d i)) ∧ (∃ L, L * A = 1) ∧
      (∃ H, B * H = 1) ∧
      M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype := by
  obtain ⟨A,d,B,hA,hB,hM⟩ := SmithPivot.exists_diagonal v M
  exact sort_diagonal v M hm A d B hA hB hM

#print axioms exists_sorted

open SmithPrefix SmithCompound Finset

/-- Prefix products are independent of every integral change of basis.
No nonsingularity assumption is required here. -/
theorem prefix_max (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (A B : Matrix (Fin n) (Fin n) v.valuationSubring)
    (hs : Antitone (fun i => v (d i)))
    (hA : ∃ L, L * A = 1) (hB : ∃ H, B * H = 1)
    (hM : M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype)
    {k : ℕ} (h : k ≤ n) :
    IsGreatest {r | ∃ i j, v (compound k M i j) = r} (v (∏ i ∈ (front h).val, d i)) := by
  obtain ⟨hu,he⟩ := SmithMax.exists_max_minor v k A d B hA hB (front h)
    (best' v d hs h)
  rw [hM]
  refine ⟨he,?_⟩
  rintro _ ⟨i,j,rfl⟩
  exact hu i j

private theorem next (d : Fin n → K) (i : Fin n) :
    v (∏ j ∈ (front (show i.val + 1 ≤ n from i.isLt)).val, d j) =
      v (d i) * v (∏ j ∈ (front i.isLt.le).val, d j) := by
  have he : (front (show i.val + 1 ≤ n from i.isLt)).val =
      insert i (front i.isLt.le).val := by
    ext j
    rw [mem_insert, mem_front, mem_front, Fin.ext_iff]
    omega
  rw [he, prod_insert (by simp), map_mul]

private theorem vanish (d : Fin n → K) (hs : Antitone (fun i => v (d i))) (i : Fin n)
    (h : v (∏ j ∈ (front i.isLt.le).val, d j) = 0) : v (d i) = 0 := by
  rw [map_prod, prod_eq_zero_iff] at h
  obtain ⟨j,hj,hzero⟩ := h
  exact le_antisymm ((hs (Fin.le_def.mpr ((mem_front _ _).mp hj).le)).trans_eq hzero) zero_le

/-- Two decreasing Smith presentations have the same ordered list of
absolute values, even if a singular matrix has a tail of zeros. -/
theorem unique (M : Matrix (Fin n) (Fin n) K) (d e : Fin n → K)
    (A B C D : Matrix (Fin n) (Fin n) v.valuationSubring)
    (hs : Antitone (fun i => v (d i))) (ht : Antitone (fun i => v (e i)))
    (hA : ∃ L, L * A = 1) (hB : ∃ H, B * H = 1)
    (hC : ∃ L, L * C = 1) (hD : ∃ H, D * H = 1)
    (hM : M = A.map v.valuationSubring.subtype * diagonal d * B.map v.valuationSubring.subtype)
    (hN : M = C.map v.valuationSubring.subtype * diagonal e * D.map v.valuationSubring.subtype) :
    ∀ i, v (d i) = v (e i) := by
  have he {k : ℕ} (h : k ≤ n) :
      v (∏ i ∈ (front h).val, d i) = v (∏ i ∈ (front h).val, e i) :=
    (prefix_max v M d A B hs hA hB hM h).unique (prefix_max v M e C D ht hC hD hN h)
  intro i
  have hu := he i.isLt.le
  by_cases hz : v (∏ j ∈ (front i.isLt.le).val, d j) = 0
  · rw [vanish v d hs i hz, vanish v e ht i (hu.symm.trans hz)]
  · have hh := he (show i.val + 1 ≤ n from i.isLt)
    rw [next v d i, next v e i, ← hu] at hh
    exact mul_right_cancel₀ hz hh

#print axioms unique

end
end SmithReductionSort
