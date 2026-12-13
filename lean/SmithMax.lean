import SmithCompound
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! Largest minor valuation of a matrix in a Smith presentation, including ties. -/
namespace SmithMax
open Set SmithCompound
open scoped NNReal
noncomputable section

variable {K I J T U : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- Integral multiplication on both sides preserves an entrywise upper bound. -/
theorem entry_bound [Fintype J] [Fintype T]
    (A : Matrix I J v.valuationSubring) (X : Matrix J T K) (B : Matrix T U v.valuationSubring)
    (D : ℝ≥0) (h : ∀ i j, v (X i j) ≤ D) (s : I) (t : U) :
    v ((A.map v.valuationSubring.subtype * X * B.map v.valuationSubring.subtype) s t) ≤ D := by
  rw [Matrix.mul_apply]
  apply v.map_sum_le
  intro j _
  rw [map_mul]
  apply le_trans (mul_le_of_le_one_right zero_le (B j t).property)
  rw [Matrix.mul_apply]
  apply v.map_sum_le
  intro i _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (A s i).property).trans (h i j)

variable [Fintype I] [Fintype J] [Fintype T] [LinearOrder I] [LinearOrder J] [LinearOrder T]

/-- Every minor is bounded by the largest product from the Smith diagonal,
and a minor attains that bound. The selected largest product may be tied or zero.
Both endpoint maps admit integral one-sided inverses. -/
theorem exists_max_minor (k : ℕ) (A : Matrix I J v.valuationSubring) (d : J → K)
    (B : Matrix J T v.valuationSubring)
    (hA : ∃ L : Matrix J I v.valuationSubring, L * A = 1)
    (hB : ∃ H : Matrix T J v.valuationSubring, B * H = 1)
    (p : powersetCard J k)
    (hmax : ∀ s : powersetCard J k, v (∏ i ∈ s.val, d i) ≤ v (∏ i ∈ p.val, d i)) :
    let M := A.map v.valuationSubring.subtype * Matrix.diagonal d * B.map v.valuationSubring.subtype
    let E := compound k M
    let D := v (∏ i ∈ p.val, d i)
    (∀ i j, v (E i j) ≤ D) ∧ ∃ i j, v (E i j) = D := by
  obtain ⟨L, hL⟩ := hA
  obtain ⟨H, hH⟩ := hB
  dsimp only
  rw [compound_smith, compound_map, compound_map]
  let X := Matrix.diagonal (fun s : powersetCard J k => ∏ i ∈ s.val, d i)
  let E := (compound k A).map v.valuationSubring.subtype * X *
    (compound k B).map v.valuationSubring.subtype
  let D := v (∏ i ∈ p.val, d i)
  have hX : ∀ i j, v (X i j) ≤ D := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [show X i i = _ from Matrix.diagonal_apply_eq _ _]
      exact hmax i
    · rw [show X i j = _ from Matrix.diagonal_apply_ne _ hij, map_zero]
      exact zero_le
  have hu : ∀ i j, v (E i j) ≤ D :=
    entry_bound v (compound k A) X (compound k B) D hX
  refine ⟨hu, ?_⟩
  obtain ⟨i₀, _⟩ := exists_minor_column k v.valuationSubring.subtype A L hL p
  obtain ⟨j₀, _⟩ := exists_minor_row k v.valuationSubring.subtype B H hH p
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun z : powersetCard I k × powersetCard T k => v (E z.1 z.2))
    ⟨(i₀, j₀), Finset.mem_univ _⟩
  refine ⟨i, j, le_antisymm (hu i j) ?_⟩
  have hr := entry_bound v (compound k L) E (compound k H) (v (E i j))
    (fun i' j' => hm (i', j') (Finset.mem_univ _)) p p
  have he : (compound k L).map v.valuationSubring.subtype * E *
      (compound k H).map v.valuationSubring.subtype = X := by
    unfold E
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      compound_inverse k v.valuationSubring.subtype L A hL, Matrix.one_mul,
      Matrix.mul_assoc, compound_inverse k v.valuationSubring.subtype B H hH, Matrix.mul_one]
  rw [he, show X p p = _ from Matrix.diagonal_apply_eq _ _] at hr
  exact hr

#print axioms entry_bound
#print axioms exists_max_minor

end
end SmithMax
