import SmithScaleEdge

/-! Interpolating two gauge competitors, including all their half-edge
bases, while varying the price parameter. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable (hT : ∀ i, ∃ z, T i z ≠ 0) (hM : ∀ e, (M e).det ≠ 0)
include hT hM

theorem whole_time (p : E → ℝ) (U W : Moves v.valuationSubring r) (u c : Sizes K r)
    {t : ℝ} (hc : ∀ h, Times v (u h) (c h) t) :
    wholePath v owner r p T M U u t = cost v owner r p T M (chart v r U W c) := by
  unfold wholePath total cost
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i _
    exact vertex_time v (fun h : Ends owner i => U h.val)
      (fun h => W h.val) (T i) (hT i) (fun h => hc h.val)
  · intro e _
    refine (edge_time v (bondsIn v r M U e) (p e) _ _ (dir v (c (e,false))) (dir v (c (e,true)))
      (time_dir v (hc (e,false))) (time_dir v (hc (e,true)))).trans ?_
    exact finish v (hM e) (p e) (U (e,false)) (U (e,true))
      (W (e,false)) (W (e,true)) _ _

variable (w : E → ℝ) (hw : ∀ e, 0 < w e) (hr : ∀ e, 0 < r e)
    {l x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (he : l = a*x+b*y)

include hw hr ha hb hab hx hy hl he

theorem scale_chart (U W : Moves v.valuationSubring r) (u c : Sizes K r)
    {t : ℝ} (ht : l*t = b*y) (hc : ∀ h, Times v (u h) (c h) t) :
    l*cost v owner r (fun e => l/w e) T M (chart v r U W c) ≤
      a*(x*cost v owner r (fun e => x/w e) T M 1) +
      b*(y*cost v owner r (fun e => y/w e) T M (chart v r U W u)) := by
  rw [← whole_time v owner r T M hT hM _ U W u c hc,
    ← whole_start v owner r _ T M hT hM U u,← whole_finish v owner r _ T M hT hM]
  unfold wholePath total
  simp only [mul_add,mul_sum]
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun e _ => ?_)
  · obtain ⟨j,hj⟩ := act_nonzero (fun h : Ends owner i => iso v (U h.val)) (hT i)
    unfold site
    exact scaled_max _ _ ⟨j,(),v.pos_iff.mpr hj⟩ ha hb hx hy hl he ht
  · have hm := pair_det (hM e) (iso v (U (e,false))) (iso v (U (e,true)))
    exact scaled_edge v _ hm (hr e) (hw e) (hc (e,false)) (hc (e,true))
      ha hb hab hx hy hl he ht

theorem scale_cost (hv : AllLengths v) (G H : Moves K r) :
    ∃ B, l*cost v owner r (fun e => l/w e) T M B ≤
      a*(x*cost v owner r (fun e => x/w e) T M G) +
      b*(y*cost v owner r (fun e => y/w e) T M H) := by
  choose W U u hu using fun h => factor v ((H*G⁻¹) h)
  have he' : H*G⁻¹ = chart v r U W u := funext hu
  let t := b*y/l
  choose c hc using fun h => time_exists v hv (u h) t
  have ht : l*t = b*y := by unfold t; field_simp
  have hi := scale_chart v owner r (move owner r T G) (moveBonds r M G)
    (fun i => act_nonzero _ (hT i)) (fun e => pair_det (hM e) _ _)
    w hw hr ha hb hab hx hy hl he U W u c ht hc
  rw [cost_mul,cost_mul,cost_mul,one_mul,← he',inv_mul_cancel_right] at hi
  exact ⟨_,hi⟩

end
end SmithGauge
