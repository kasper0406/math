import SmithSquareClosure

/-! No assumption on the value group beyond nontriviality. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable (v : Valuation K ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)


variable {P : V → Type} [∀ x,Fintype (P x)] (H : (∀ x,P x) → K)
    (j : ∀ x,P x) (hj : H j ≠ 0)

include h hp hi hj in
theorem overlap (hv : v.IsNontrivial) (hb : OverlapRanks owner F H) :
    regularized v owner p (physicalProduct F H) =
      regularized v owner p F + regularized v owner p H := by
  obtain ⟨w,he,hw⟩ := closure v hv
  have hm : (fun x => eta v (physicalProduct F H x)) =
      physicalProduct (fun x => eta v (F x)) (fun x => eta v (H x)) :=
    funext fun _ => map_mul _ _ _
  rw [completion_eq v owner p h hp _ (fun x => (i x,j x)) (mul_ne_zero hi hj),hm,
    completion_eq v owner p h hp F i hi,completion_eq v owner p h hp H j hj]
  exact transfer (lifted v) w he owner p h hp _ i ((map_ne_zero_iff _ (eta v).injective).mpr hi)
    _ j ((map_ne_zero_iff _ (eta v).injective).mpr hj) (dense_of_algClosed w hw)
    (Limit.map_overlapRanks (lifted v) owner (eta v) F H hb)

def embed := (algebraMap (Hat v) (Closed v)).comp (eta v)

include h hp hi in
theorem value (w : Valuation (Closed v) ℝ≥0)
    (he : ∀ x, w (algebraMap (Hat v) (Closed v) x) = lifted v x)
    (hw : w.IsNontrivial) (hd : DetectionAtEnds owner) :
    regularized v owner p F = treeInf w owner p (fun x => embed v (F x)) := by
  rw [completion_eq v owner p h hp F i hi]
  exact geometric _ w he owner p h hp _ i ((map_ne_zero_iff _ (eta v).injective).mpr hi) hw hd

include h hp hi hj in
theorem detected (hv : v.IsNontrivial) (hd : DetectionAtEnds owner) :
    regularized v owner p (physicalProduct F H) =
      regularized v owner p F + regularized v owner p H := by
  obtain ⟨w,he,hw⟩ := closure v hv
  have hm : (fun x => embed v (physicalProduct F H x)) =
      physicalProduct (fun x => embed v (F x)) (fun x => embed v (H x)) :=
    funext fun _ => map_mul _ _ _
  rw [value v owner p h hp _ (fun x => (i x,j x)) (mul_ne_zero hi hj) w he hw hd,hm,
    value v owner p h hp F i hi w he hw hd,value v owner p h hp H j hj w he hw hd]
  exact h.product_eq w owner p _ _ hd hw hp i j ((map_ne_zero_iff _ (embed v).injective).mpr hi)
    ((map_ne_zero_iff _ (embed v).injective).mpr hj)

#print axioms overlap
#print axioms detected
#print axioms value

end
end SmithGauge.Square
