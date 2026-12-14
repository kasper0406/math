import SmithSquareExact

/-! Equality with an unregularized cost above or below a change of fields. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)

include h hp hi in
theorem narrow (hv : DenseLengths v) (hb : OverlapRanks owner F F) :
    regularized v owner p F = treeInf v owner p F := by
  apply no_gap v owner p h hp F i hi
  intro n _
  apply h.overlap_product v owner p _ _ _ hv hp _ _ (Descent.nonzero F i hi n) hi
  intro x
  rcases hb x with he|⟨l,k,hne,ht⟩
  · exact Or.inl he
  exact Or.inr ⟨l,k,hne,fun j hj d hd => Or.inr ((ht j hj d hd).elim id id)⟩

include h hp hi in
theorem at_most : regularized v owner p F ≤ treeInf v owner p F := by
  simpa only [Descent.first v owner p h hp F i hi,Nat.cast_one,div_one]
    using regularized_le owner p v h hp F i hi 1 one_ne_zero

include hφ h hp hi in
theorem trap [Algebra.IsAlgebraic K L] :
    regularized v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) ∧
    treeInf w owner p (fun x => algebraMap K L (F x)) ≤ treeInf v owner p F := by
  rw [algebraic v w hφ owner p h hp F i hi]
  exact ⟨at_most _ owner p h hp _ i ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi),
    scalar_le owner p h hp hφ F i hi⟩

include hφ h hp hi in
theorem unchanged [Algebra.IsAlgebraic K L] (hv : DenseLengths v) (hb : OverlapRanks owner F F) :
    treeInf w owner p (fun x => algebraMap K L (F x)) = treeInf v owner p F := by
  have ht := trap v w hφ owner p h hp F i hi
  rw [narrow v owner p h hp F i hi hv hb] at ht
  exact le_antisymm ht.2 ht.1

include hφ h hp hi in
theorem geometric [Algebra.IsAlgebraic K L] [IsAlgClosed L] (hw : w.IsNontrivial)
    (hd : DetectionAtEnds owner) :
    regularized v owner p F = treeInf w owner p (fun x => algebraMap K L (F x)) := by
  rw [algebraic v w hφ owner p h hp F i hi]
  have hx := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi
  exact no_gap w owner p h hp _ i hx fun n _ =>
    h.product_eq w owner p _ _ hd hw hp _ _ (Descent.nonzero _ i hx n) hx

#print axioms narrow
#print axioms trap
#print axioms unchanged
#print axioms geometric

end
end SmithGauge.Square
