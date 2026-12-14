import SmithLimitMatch

/-! A loss of C per vertex and per incident half-edge suffices. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] {r : I → ℕ}

theorem site (T : Slot P r → L) (S' : Slot P r → Ext v)
    (U V : ∀ i, Gauge v.valuationSubring (r i)) {C : ℝ}
    (hS : ∀ u, S' u ≠ 0 → Survives v C (act (fun i => iso v (V i)) T u))
    (x : ∀ i, Fin (r i) → Lˣ) (G : ∀ i, Gauge (Ext v) (r i))
    (z : ∀ i, Fin (r i) → ℝ)
    (hz : ∀ i j k, (G i).val j k ≠ 0 → dir v (x i) k - C ≤ z i j) (u : Slot P r)
    (hu : act G S' u ≠ 0) :
    -vertex v (act (fun i => iso v (U i) * scale (x i) * iso v (V i)) T)
      - (C + ∑ _ : I, C) ≤ ∑ i, z i (u.2 i) := by
  let S := act (fun i => iso v (V i)) T
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hy
  obtain ⟨he,hc⟩ := hS (u.1,y) ht
  change -C ≤ Real.log (v (S (u.1,y))) at hc
  have hs : ∃ t, S t ≠ 0 := ⟨_,v.pos_iff.mp he⟩
  rw [act_mul,act_mul,vertex_iso v U _ (act_nonzero (fun i => scale (x i)) hs)]
  have hw (i) : 0 < v (coeff (x i) (y i)) := v.pos_iff.mpr (x i (y i)).ne_zero
  have hv := log_le_vertex v (act (fun i => scale (x i)) S) (u.1,y) (by
    rw [act_scale,map_mul,map_prod]
    exact mul_pos (prod_pos fun i _ => hw i) he)
  rw [act_scale,map_mul,map_prod,NNReal.coe_mul,
    Real.log_mul (NNReal.coe_pos.mpr (prod_pos fun i _ => hw i)).ne' (NNReal.coe_pos.mpr he).ne',
    NNReal.coe_prod,Real.log_prod (fun i _ => (NNReal.coe_pos.mpr (hw i)).ne')] at hv
  have hj : (∑ i, (-Real.log (v (coeff (x i) (y i))) - C)) ≤ ∑ i, z i (u.2 i) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := hz i _ _ (prod_ne_zero_iff.mp hp i hi)
    simpa [dir,delta,coeff] using hi'
  apply le_trans _ hj
  rw [sum_sub_distrib,sum_neg_distrib]
  change -vertex v (act (fun i => scale (x i)) S) - _ ≤ _
  linarith

#print axioms site

end
end SmithGauge.Limit
