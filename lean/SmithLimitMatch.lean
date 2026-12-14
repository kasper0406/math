import SmithLimitEdge

/-! Match in the ultralimit field with the actual endpoint scores.
The ordering may change with the competitor. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n : ℕ}

theorem matched (hn : 0 < n) (U V X Y : Gauge v.valuationSubring n)
    (Z W : Gauge (Ext v) n) {C : ℝ} (hC : 0 ≤ C)
    (hM : Minors v C (pair 1 (iso v V) (iso v Y)) (pair 1 Z W))
    (a b : Fin n → Lˣ) {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    ∃ (G H : Gauge (Ext v) n) (z t : Fin n → ℝ),
      pair (pair 1 Z W) G H = 1 ∧
      (∀ i j, G.val i j ≠ 0 → dir v a j - C ≤ z i) ∧
      (∀ i j, H.val i j ≠ 0 → dir v b j - C ≤ t i) ∧
      partitionFee w (fun i => l*z i) (fun i => l*t i) ≤ l * logCost v (l/w)
        (pair 1 (iso v U * scale a * iso v V) (iso v X * scale b * iso v Y)) := by
  have hm := pair_det (show (1 : Sq (Ext v) n).det ≠ 0 by simp) Z W
  obtain ⟨A,B,p,q,he,ha,hb,ho,hmin⟩ := SmithPivotFlag.flag _ hm (dir v a) (dir v b)
  rw [he,det_mul,det_transpose] at hm
  obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hm
  let G := ((Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (isUnit_iff_ne_zero.mpr
    (by rw [det_transpose]; exact hA))).unit
  let H := ((Matrix.isUnit_iff_isUnit_det Bᵀ).mpr (isUnit_iff_ne_zero.mpr
    (by rw [det_transpose]; exact hB))).unit
  refine ⟨G,H,fun i => dir v a (p i)-C,fun i => dir v b (q i)-C,?_,
    fun i j h => sub_le_sub (ha j i h) le_rfl,fun i j h => sub_le_sub (hb j i h) le_rfl,?_⟩
  · apply identity_pair
    change _ = Aᵀᵀ * Bᵀ
    rw [transpose_transpose,he]
  · rw [← SmithGauge.finish v (show (1 : Matrix (Fin n) (Fin n) L).det ≠ 0 by simp)
      (l/w) V Y U X a b]
    exact pay v _ _ _ _ p q hC hM hmin hn ho hl hw

#print axioms matched

end
end SmithGauge.Limit
