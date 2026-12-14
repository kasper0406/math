import SmithBridgeForest
import SmithBridgeSlope

/-! Path-supported cut ranks of one input suffice for support
and tangent additivity on trees, with no restriction on the other. -/
namespace SmithGauge.Limit
open Filter Topology Ultra
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) {Q P : V → Type} [∀ x, Fintype (Q x)] [∀ x, Fintype (P x)]
    {K : Type} [Field K] [IsAlgClosed K] (ψ : K →+* L)
    (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K) (w : E → ℝ)

open Matrix
include v in
omit [IsAlgClosed K] in
theorem map_pathRanks (h : PathRanks owner F) :
    PathRanks owner (fun x => ψ (F x)) := by
  classical
  intro x
  rcases h x with he | ⟨l,r,hne,hr⟩
  · exact Or.inl he
  refine Or.inr ⟨l,r,hne,fun i hi side hs => ?_⟩
  let W := Matrix.of fun a b => F (splice side a b)
  change (W.map ψ).rank ≤ 1
  obtain ⟨d,U,V,_,_,_,he,_⟩ := SmithIdeal.minimal (v.comap ψ) W
  have hm := congrArg (fun M => (M : Matrix (∀ x,Q x) (∀ x,Q x) K).map ψ) he
  simp only [Matrix.map_mul] at hm
  rw [hm]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans
    ((Fintype.card_fin _).le.trans (hr i hi side hs)))

omit [IsAlgClosed K] in
theorem thin_rate (h : TreeIncidence owner) (hb : PathRanks owner F)
    (hv : DenseLengths v) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) (t : ℝ) (ht : 0 < t) :
    rate v owner w (fun x => ψ (physicalProduct F H x)) t =
      rate v owner w (fun x => ψ (F x)) t + rate v owner w (fun x => ψ (H x)) t := by
  have he : (fun x => ψ (physicalProduct F H x)) =
      physicalProduct (fun x => ψ (F x)) (fun x => ψ (H x)) := funext fun _ => map_mul ψ _ _
  rw [he,rate,rate,rate,← mul_add,h.thin_product v owner _ _ _ (map_pathRanks v owner ψ F hb) hv
    (fun e => div_pos ht (hw e)) i j ((map_ne_zero_iff ψ ψ.injective).mpr hi)
    ((map_ne_zero_iff ψ ψ.injective).mpr hj)]

include ψ in
theorem thin_support (h : TreeIncidence owner) (hb : PathRanks owner F)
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
  exact (thin_rate v owner ψ F H w h hb hv hw i hi j hj t ht).symm

theorem thin_slope (h : TreeIncidence owner) (hb : PathRanks owner F)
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
  rw [sec,sec,sec,thin_rate v owner ψ F H w h hb hv hw i hi j hj t ht,
    thin_support v owner ψ F H w h hb hv hw i hi j hj]
  ring

section Ground
variable (u : Valuation K ℝ≥0)

include u in
theorem thin_support_add (h : TreeIncidence owner) (hd : PathRanks owner F)
    (hu : u.IsNontrivial) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    supportInf owner w (physicalProduct F H) = supportInf owner w F + supportInf owner w H :=
  thin_support u owner (RingHom.id K) F H w h hd (dense_of_algClosed u hu) hw i hi j hj

theorem thin_tangent_add (h : TreeIncidence owner) (hd : PathRanks owner F)
    (hu : u.IsNontrivial) (hw : ∀ e, 0 < w e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0) :
    tangent (rate u owner w (physicalProduct F H)) (supportInf owner w (physicalProduct F H)) =
      tangent (rate u owner w F) (supportInf owner w F) +
      tangent (rate u owner w H) (supportInf owner w H) :=
  thin_slope u owner (RingHom.id K) F H w h hd (dense_of_algClosed u hu) hw i hi j hj

#print axioms thin_support_add
#print axioms thin_tangent_add
end Ground

section Stages
variable (p : E → ℝ)
variable [Algebra K L] [Algebra.IsAlgebraic K L]
    (w : Valuation L ℝ≥0)

omit [IsAlgClosed K] in
theorem thin_stages (h : TreeIncidence owner) (hg : PathRanks owner F)
    (hw : DenseLengths w) (hp : ∀ e, 0 < p e)
    (i : ∀ x, Q x) (j : ∀ x, P x) (hi : F i ≠ 0) (hj : H j ≠ 0) :
    treeStages owner p (physicalProduct F H) w = treeStages owner p F w + treeStages owner p H w := by
  have hn : physicalProduct F H (fun x => (i x,j x)) ≠ 0 := mul_ne_zero hi hj
  have he : (fun a => algebraMap K L (physicalProduct F H a)) =
      physicalProduct (fun a => algebraMap K L (F a)) (fun a => algebraMap K L (H a)) :=
    funext fun _ => map_mul _ _ _
  rw [← TreeIncidence.stages owner p _ w h hp _ hn,he,
    ← TreeIncidence.stages owner p F w h hp i hi,← TreeIncidence.stages owner p H w h hp j hj]
  exact h.thin_product w owner p _ _ (map_pathRanks w owner (algebraMap K L) F hg) hw hp i j
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi)
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hj)

#print axioms thin_stages
end Stages

#print axioms thin_support
#print axioms thin_slope
end
end SmithGauge.Limit
