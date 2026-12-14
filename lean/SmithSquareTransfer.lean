import SmithSquareCuts

/-! Regularization commutes with completion and algebraic extension. -/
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

variable {P : V → Type} [∀ x,Fintype (P x)] (H : (∀ x,P x) → K)
    (j : ∀ x,P x) (hj : H j ≠ 0)

include h hp hi in
theorem completion_eq :
    regularized v owner p F = regularized (lifted v) owner p (fun x => eta v (F x)) := by
  apply regularized_eq owner p h hp (lift_eta v) F i hi 0
  intro m
  rw [add_zero]
  exact (completion owner v (lifted v) (eta v) (lift_eta v) (image v) _ h p hp _
    (Descent.nonzero F i hi m)).le

include h hp hi hj in
theorem dense_add (hv : DenseLengths v) (hb : OverlapRanks owner F H) :
    regularized v owner p (physicalProduct F H) =
      regularized v owner p F + regularized v owner p H := by
  apply tendsto_nhds_unique
    (Descent.limit v owner p _ h hp (fun x => (i x,j x)) (mul_ne_zero hi hj))
  apply Filter.Tendsto.congr' _ ((Descent.limit v owner p F h hp i hi).add
    (Descent.limit v owner p H h hp j hj))
  apply Filter.Eventually.of_forall
  intro m
  dsimp only
  rw [pair_power v owner p h hp F H i hi j hj m,← add_div,
    h.overlap_product v owner p _ _ (grouped owner F i hi H j hj hb m) hv hp _ _
      (Descent.nonzero F i hi m) (Descent.nonzero H j hj m)]

include hφ h hp hi hj in
theorem transfer [Algebra.IsAlgebraic K L] (hw : DenseLengths w) (hb : OverlapRanks owner F H) :
    regularized v owner p (physicalProduct F H) =
      regularized v owner p F + regularized v owner p H := by
  have he : (fun x => algebraMap K L (physicalProduct F H x)) =
      physicalProduct (fun x => algebraMap K L (F x)) (fun x => algebraMap K L (H x)) :=
    funext fun _ => map_mul _ _ _
  rw [algebraic v w hφ owner p h hp _ (fun x => (i x,j x)) (mul_ne_zero hi hj),he,
    algebraic v w hφ owner p h hp F i hi, algebraic v w hφ owner p h hp H j hj]
  exact dense_add w owner p h hp _ i ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi)
    _ j ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hj) hw
    (Limit.map_overlapRanks w owner (algebraMap K L) F H hb)

#print axioms completion_eq
#print axioms dense_add
#print axioms transfer

end
end SmithGauge.Square
