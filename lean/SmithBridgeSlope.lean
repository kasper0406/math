import SmithBridgePath
import SmithLimitCompare

/-! On paths, the geometric support term and the zero-parameter
right derivative are separately additive. The field of evaluation
can be any densely valued extension of the coefficient field. -/
namespace SmithGauge.Limit
open Filter Topology Ultra
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) {Q P : V → Type} [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)]
    {K : Type} [Field K] [IsAlgClosed K] (ψ : K →+* L)
    (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K) (w : E → ℝ)

omit [IsAlgClosed K] in
theorem rate_of_branches (h : TreeIncidence owner) (hb : Branches (Residue (norm v)) owner)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) (t : ℝ) (ht : 0 < t) :
    rate v owner w (fun x => ψ (physicalProduct F H x)) t =
      rate v owner w (fun x => ψ (F x)) t + rate v owner w (fun x => ψ (H x)) t := by
  have he : (fun x => ψ (physicalProduct F H x)) =
      physicalProduct (fun x => ψ (F x)) (fun x => ψ (H x)) := funext fun _ => map_mul ψ _ _
  rw [he,rate,rate,rate,← mul_add,h.product_of_branches v owner _ _ _ hb hv
    (fun e => div_pos ht (hw e)) i j ((map_ne_zero_iff ψ ψ.injective).mpr hi)
    ((map_ne_zero_iff ψ ψ.injective).mpr hj)]

include ψ in
theorem support_of_branches (h : TreeIncidence owner) (hb : Branches (Residue (norm v)) owner)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    supportInf owner w (physicalProduct F H) = supportInf owner w F + supportInf owner w H := by
  have hf := value v owner ψ F h hv i hi w hw
  have hg := value v owner ψ H h hv j hj w hw
  have hh := value v owner ψ (physicalProduct F H) h hv (fun x => (i x,j x))
    (mul_ne_zero hi hj) w hw
  apply tendsto_nhds_unique hh
  refine (hf.add hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rate_of_branches v owner ψ F H w h hb hv hw i hi j hj t ht).symm

def slope := tangent (rate v owner w (fun x => ψ (F x))) (supportInf owner w F)

theorem slope_tends (h : TreeIncidence owner) (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) :
    Tendsto (sec (rate v owner w (fun x => ψ (F x))) (supportInf owner w F))
      (𝓝[>] 0) (𝓝 (slope v owner ψ F w)) := by
  obtain ⟨k,hk,hmax⟩ := maximum v ψ F i hi
  obtain ⟨_,_,he⟩ := finite_place v owner ψ F h hv k hk hmax
  exact (he w hw).1.tends

theorem slope_of_branches (h : TreeIncidence owner) (hb : Branches (Residue (norm v)) owner)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    slope v owner ψ (physicalProduct F H) w = slope v owner ψ F w + slope v owner ψ H w := by
  have hf := slope_tends v owner ψ F w h hv hw i hi
  have hg := slope_tends v owner ψ H w h hv hw j hj
  have hh := slope_tends v owner ψ (physicalProduct F H) w h hv hw (fun x => (i x,j x))
    (mul_ne_zero hi hj)
  apply tendsto_nhds_unique hh
  refine (hf.add hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [sec,sec,sec,rate_of_branches v owner ψ F H w h hb hv hw i hi j hj t ht,
    support_of_branches v owner ψ F H w h hb hv hw i hi j hj]
  ring

include ψ in
theorem path_support (h : TreeIncidence owner) (hd : LowDegree owner)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    supportInf owner w (physicalProduct F H) = supportInf owner w F + supportInf owner w H :=
  support_of_branches v owner ψ F H w h (hd.branches _) hv hw i hi j hj

theorem path_slope (h : TreeIncidence owner) (hd : LowDegree owner)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    slope v owner ψ (physicalProduct F H) w = slope v owner ψ F w + slope v owner ψ H w :=
  slope_of_branches v owner ψ F H w h (hd.branches _) hv hw i hi j hj

section Ground
variable (u : Valuation K ℝ≥0)

include u in
theorem support_add (h : TreeIncidence owner) (hd : LowDegree owner)
    (hu : u.IsNontrivial) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    supportInf owner w (physicalProduct F H) = supportInf owner w F + supportInf owner w H :=
  path_support u owner (RingHom.id K) F H w h hd (dense_of_algClosed u hu) hw i hi j hj

theorem tangent_add (h : TreeIncidence owner) (hd : LowDegree owner)
    (hu : u.IsNontrivial) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    tangent (rate u owner w (physicalProduct F H)) (supportInf owner w (physicalProduct F H)) =
      tangent (rate u owner w F) (supportInf owner w F) +
      tangent (rate u owner w H) (supportInf owner w H) :=
  path_slope u owner (RingHom.id K) F H w h hd (dense_of_algClosed u hu) hw i hi j hj

#print axioms support_add
#print axioms tangent_add
end Ground

#print axioms rate_of_branches
#print axioms path_support
#print axioms path_slope
end
end SmithGauge.Limit
