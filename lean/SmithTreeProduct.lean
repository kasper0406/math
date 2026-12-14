import SmithTreeInf

/-! Intrinsic product inequalities with no supplied presentations.
All edges use the uniquely oriented separating cut on the given tree. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

open Ultra SmithMixed.Flag

variable {P : V → Type} [∀ x, Fintype (P x)] (F : (∀ x, Q x) → K) (H : (∀ x, P x) → K)
    (s : E → ℕ) (S : Tables K owner s P) (N : Bonds K s)

def physicalProduct (a : ∀ x, Q x × P x) := F (fun x => (a x).1) * H (fun x => (a x).2)

omit [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)] [DecidableEq V] in
theorem evaluate_physical :
    evaluate owner (r*s) (joinTables owner r s T S) (joinBonds r s M N) =
      physicalProduct (evaluate owner r T M) (evaluate owner s S N) :=
  funext fun a => evaluate_join owner r s T S M N (fun x => (a x).1) (fun x => (a x).2)

omit [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)] [DecidableEq V] in
theorem TreeIncidence.common (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hu : FullCuts owner s S N) :
    CommonCuts owner r T M s S N := by
  intro e
  obtain ⟨d,hd,hd'⟩ := ht e
  obtain ⟨f,hf,hf'⟩ := hu e
  obtain rfl := h.unique owner hd hf
  exact ⟨d,hd,hd',hf'⟩

theorem TreeIncidence.product_le (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct F H) ≤ treeInf v owner p F + treeInf v owner p H := by
  obtain ⟨r,T,M,he,ht,h₁⟩ := h.realize_inf v owner p F hp i hi
  obtain ⟨s,S,N,hf,hu,h₂⟩ := h.realize_inf v owner p H hp j hj
  subst F H
  have hc := TreeIncidence.common owner r T M s S N h ht hu
  have hm := (CommonCuts.full owner r T M s S N hc).2.2
  have hn := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [h₁,h₂,← evaluate_physical owner r T M s S N,treeInf,FullCuts.all_inf v owner _ p _ _ hm hp _ hn]
  exact orbitInf_join_le v owner r s p T S M N hp i j hi hj

/-- The outstanding input is independent of the field of definition of
the physical coefficients. It concerns a single rationally flagged family. -/
def DetectionAtEnds : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∀ x, Joint.RationalDetection k (Ends owner x)

theorem TreeIncidence.product_eq [IsAlgClosed K] (h : TreeIncidence owner)
    (hdet : DetectionAtEnds owner) (hv : v.IsNontrivial) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct F H) = treeInf v owner p F + treeInf v owner p H := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  obtain ⟨r,T,M,he,ht⟩ := h.minimal v owner F i hi
  obtain ⟨s,S,N,hf,hu⟩ := h.minimal v owner H j hj
  subst F H
  have hc := TreeIncidence.common owner r T M s S N h ht hu
  have hn := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [← evaluate_physical owner r T M s S N]
  unfold treeInf
  rw [all_eq_full v owner p _ h.cuts hp _ hn,all_eq_full v owner p _ h.cuts hp i hi,
    all_eq_full v owner p _ h.cuts hp j hj]
  exact CommonCuts.full_add_detection v owner r p T M s S N hc hp i j hi hj
    (dense_of_algClosed v hv) (hdet _)

variable {L : Type} [Field L] [IsAlgClosed L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (w : Valuation L ℝ≥0)

theorem TreeIncidence.stages_add (h : TreeIncidence owner) (hdet : DetectionAtEnds owner)
    (hw : w.IsNontrivial) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeStages owner p (physicalProduct F H) w = treeStages owner p F w + treeStages owner p H w := by
  have hn : physicalProduct F H (fun x => (i x,j x)) ≠ 0 := mul_ne_zero hi hj
  have he : (fun a => algebraMap K L (physicalProduct F H a)) =
      physicalProduct (fun a => algebraMap K L (F a)) (fun a => algebraMap K L (H a)) :=
    funext fun _ => map_mul _ _ _
  rw [← TreeIncidence.stages owner p _ w h hp _ hn,he,
    ← TreeIncidence.stages owner p F w h hp i hi,← TreeIncidence.stages owner p H w h hp j hj]
  exact h.product_eq w owner p _ _ hdet hw hp i j
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi)
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hj)

end
end SmithGauge
