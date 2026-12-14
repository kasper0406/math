import SmithReductionEdge

/-! Any nonzero residue coefficient survives with valuation one. The
allowed second change of basis only increases its incident scores. -/
namespace SmithGauge.Reduction
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n k : ℕ}

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] {r : I → ℕ}

theorem site (T : Slot P r → v.valuationSubring) (U V : ∀ i, Gauge v.valuationSubring (r i))
    (x : ∀ i, Fin (r i) → Lˣ) (G : ∀ i, Gauge (Residue v) (r i))
    (z : ∀ i, Fin (r i) → ℝ)
    (hz : ∀ i j k, (G i).val j k ≠ 0 → dir v (x i) k ≤ z i j) (u : Slot P r)
    (hu : act G (act (fun i => red v (V i)) (residueTable v T)) u ≠ 0) :
    -vertex v (act (fun i => iso v (U i) * scale (x i) * iso v (V i)) (castTable v T))
      ≤ ∑ i, z i (u.2 i) := by
  let S := act (fun i => iso v (V i)) (castTable v T)
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hy
  have he : v (S (u.1,y)) = 1 := (reduction_act v T V (u.1,y)).mp ht
  have hs : ∃ t, S t ≠ 0 :=
    ⟨_,v.ne_zero_iff.mp (by rw [he]; exact one_ne_zero)⟩
  rw [act_mul,act_mul,vertex_iso v U _ (act_nonzero (fun i => scale (x i)) hs)]
  have hw (i) : 0 < v (coeff (x i) (y i)) := v.pos_iff.mpr (x i (y i)).ne_zero
  have hv := log_le_vertex v (act (fun i => scale (x i)) S) (u.1,y) (by
    rw [act_scale,map_mul,he,mul_one,map_prod]
    exact prod_pos fun i _ => hw i)
  rw [act_scale,map_mul,he,mul_one,map_prod,NNReal.coe_prod,Real.log_prod
    (fun i _ => (NNReal.coe_pos.mpr (hw i)).ne')] at hv
  refine (neg_le_neg hv).trans ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := hz i _ _ (prod_ne_zero_iff.mp hp i hi)
  simpa [dir,delta,coeff] using hi'

omit [Fintype I] [DecidableEq I] [Fintype P] in
theorem identity_pair {k : Type} [Field k] (M : Matrix (Fin n) (Fin n) k)
    (G H : Gauge k n) (h : M = G.valᵀ*H.val) : pair M G H = 1 := by
  rw [pair,h,← Matrix.mul_assoc,← transpose_mul,G.val_inv,transpose_one,Matrix.one_mul,H.val_inv]

#print axioms site

end
end SmithGauge.Reduction
