import SmithSquare

/-! A finite algebraic spanning family still spans after completing both fields.
Its cardinality bounds the completed degree. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] [FiniteDimensional K L]
  {A B : Type} [NontriviallyNormedField A] [NormedField B] [CompleteSpace A]
  [Algebra A B] [ContinuousSMul A B]
  (f : K →+* A) (g : L →+* B)
  (comm : ∀ x, g (algebraMap K L x) = algebraMap A B (f x))
  (hd : DenseRange g)

include comm hd in
theorem finite : FiniteDimensional A B ∧ finrank A B ≤ finrank K L := by
  let b := finBasis K L
  let y := fun i => g (b i)
  let S := Submodule.span A (Set.range y)
  let : FiniteDimensional A S := Module.Finite.span_of_finite A (Set.finite_range y)
  have hc : IsClosed (S : Set B) := S.closed_of_finiteDimensional
  have hh : Set.range g ⊆ (S : Set B) := by
    rintro _ ⟨z,rfl⟩
    change g z ∈ S
    rw [← b.sum_repr z,map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [Algebra.smul_def,map_mul,comm,← Algebra.smul_def]
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f:=y) i))
  have hs : S = ⊤ := eq_top_iff.mpr fun x _ => closure_minimal hh hc (hd x)
  constructor
  · apply Module.finite_def.mpr
    rw [← hs]
    exact Submodule.fg_span (Set.finite_range y)
  · have hl : finrank A S ≤ Fintype.card (Fin (finrank K L)) := finrank_range_le_card y
    rwa [hs,finrank_top,Fintype.card_fin] at hl

#print axioms finite

end
end SmithGauge.Square
