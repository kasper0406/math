import SmithBridgeNetwork

/-! Product equality on paths. There is no assumption on the residue
field. The valued field only needs dense logarithmic value group. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra SmithMixed.Flag
open scoped Kronecker

variable (s : E → ℕ) {P : V → Type} [∀ x, Fintype (P x)]
    (S : Tables K owner s P) (N : Bonds K s)

open SmithReductionSpectrum

theorem CommonCuts.full_add_branch
    (h : CommonCuts owner r T M s S N) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0)
    (hv : DenseLengths v)
    (hb : Branches (Residue (norm v)) owner) :
    sInf (fullValues v owner p (evaluate owner (r*s)
      (joinTables owner r s T S) (joinBonds r s M N))) =
      sInf (fullValues v owner p (evaluate owner r T M)) +
      sInf (fullValues v owner p (evaluate owner s S N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := CommonCuts.full owner r T M s S N h
  have ht := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [FullCuts.full_range v owner (r*s) p _ _ h₃ _ ht,
    FullCuts.full_range v owner r p _ _ h₁ i hi, FullCuts.full_range v owner s p _ _ h₂ j hj]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy,he⟩ := FullCuts.add_iff v owner r p T M s S N h₁ h₂ hp
    (widths_pos owner r T M i hi) (widths_pos owner s S N j hj) i j hi hj hv
  exact he.mpr (branch_test (norm v) hx hy hb)

variable (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K)
theorem TreeIncidence.product_of_branches (h : TreeIncidence owner)
    (hb : Branches (Residue (norm v)) owner) (hv : DenseLengths v) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct F H) = treeInf v owner p F + treeInf v owner p H := by
  obtain ⟨r,T,M,he,ht⟩ := h.minimal v owner F i hi
  obtain ⟨s,S,N,hf,hu⟩ := h.minimal v owner H j hj
  subst F H
  have hc := TreeIncidence.common owner r T M s S N h ht hu
  have hn := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [← evaluate_physical owner r T M s S N]
  unfold treeInf
  rw [all_eq_full v owner p _ h.cuts hp _ hn,all_eq_full v owner p _ h.cuts hp i hi,
    all_eq_full v owner p _ h.cuts hp j hj]
  exact CommonCuts.full_add_branch v owner r p T M s S N hc hp i j hi hj hv hb

variable (w : E → ℝ) (l : ℝ)
theorem TreeIncidence.price_of_branches (h : TreeIncidence owner)
    (hb : Branches (Residue (norm v)) owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l := by
  by_cases hf : F = 0
  · subst F
    have hu : physicalProduct (0 : (∀ x,Q x) → K) H = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct F (0 : (∀ x,P x) → K) = 0 := by ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hh : physicalProduct F H ≠ 0 := fun he =>
    mul_ne_zero hi hj (congrFun he (fun x => (i x,j x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,treePrice_nonzero _ _ _ _ _ hf,
    treePrice_nonzero _ _ _ _ _ hg,← WithBot.coe_add,← mul_add,
    h.product_of_branches v owner _ F H hb hv (fun e => div_pos hl (hw e)) i j hi hj]

/-- All tensors, including zero, and unrestricted gauges on the product. -/
theorem TreeIncidence.path_price (h : TreeIncidence owner)
    (hg : LowDegree owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l :=
  h.price_of_branches v owner F H w l (hg.branches _) hv hw hl

/-- At branching vertices only, the remaining input asks about a single
rational family over algebraically closed fields. -/
theorem TreeIncidence.price_detection_branch [IsAlgClosed K] (h : TreeIncidence owner)
    (hb : ∀ (k : Type) [Field k] [IsAlgClosed k], Branches k owner)
    (hv : v.IsNontrivial) (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.price_of_branches v owner F H w l (hb _) (dense_of_algClosed v hv) hw hl

section Stages
variable {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (w : Valuation L ℝ≥0)

theorem TreeIncidence.path_stages (h : TreeIncidence owner) (hg : LowDegree owner)
    (hw : DenseLengths w) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeStages owner p (physicalProduct F H) w = treeStages owner p F w + treeStages owner p H w := by
  have hn : physicalProduct F H (fun x => (i x,j x)) ≠ 0 := mul_ne_zero hi hj
  have he : (fun a => algebraMap K L (physicalProduct F H a)) =
      physicalProduct (fun a => algebraMap K L (F a)) (fun a => algebraMap K L (H a)) :=
    funext fun _ => map_mul _ _ _
  rw [← TreeIncidence.stages owner p _ w h hp _ hn,he,
    ← TreeIncidence.stages owner p F w h hp i hi,← TreeIncidence.stages owner p H w h hp j hj]
  exact h.product_of_branches w owner p _ _ (hg.branches _) hw hp i j
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi)
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hj)

#print axioms TreeIncidence.path_price
#print axioms TreeIncidence.price_detection_branch
#print axioms TreeIncidence.path_stages
end Stages
end
end SmithGauge
