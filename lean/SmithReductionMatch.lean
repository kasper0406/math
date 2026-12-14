import SmithReductionSite
import SmithPivotFlag

/-! Simultaneous control of a pairing and both incident supports. -/
namespace SmithGauge.Reduction
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound IsLocalRing
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {n : ℕ}

theorem matched (hn : 0 < n) (U V X Y : Gauge v.valuationSubring n)
    (a b : Fin n → Lˣ) {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    ∃ (G H : Gauge (Residue v) n) (z t : Fin n → ℝ),
      pair (pair 1 (red v V) (red v Y)) G H = 1 ∧
      (∀ i j, G.val i j ≠ 0 → dir v a j ≤ z i) ∧
      (∀ i j, H.val i j ≠ 0 → dir v b j ≤ t i) ∧
      partitionFee w (fun i => l*z i) (fun i => l*t i) ≤ l * logCost v (l/w)
        (pair 1 (iso v U * scale a * iso v V) (iso v X * scale b * iso v Y)) := by
  let M := V.invᵀ * Y.inv
  have hr : M.map (residue _) = pair 1 (red v V) (red v Y) := by
    rw [pair,Matrix.mul_one]
    change (residue _).mapMatrix (V.invᵀ * Y.inv) = _
    rw [map_mul]
    rfl
  have hc : M.map v.valuationSubring.subtype = pair 1 (iso v V) (iso v Y) := by
    rw [pair,Matrix.mul_one]
    change v.valuationSubring.subtype.mapMatrix (V.invᵀ * Y.inv) = _
    rw [map_mul]
    rfl
  have hm := pair_det (show (1 : Matrix (Fin n) (Fin n) (Residue v)).det ≠ 0 by simp)
    (red v V) (red v Y)
  rw [← hr] at hm
  obtain ⟨A,B,p,q,hM,ha,hb,ho,hmin⟩ := SmithPivotFlag.flag _ hm (dir v a) (dir v b)
  rw [hM,det_mul,det_transpose] at hm
  obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hm
  let G := ((Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (isUnit_iff_ne_zero.mpr
    (by rw [det_transpose]; exact hA))).unit
  let H := ((Matrix.isUnit_iff_isUnit_det Bᵀ).mpr (isUnit_iff_ne_zero.mpr
    (by rw [det_transpose]; exact hB))).unit
  refine ⟨G,H,fun i => dir v a (p i),fun i => dir v b (q i),?_,
    fun i j => ha j i,fun i j => hb j i,?_⟩
  · apply identity_pair
    change _ = Aᵀᵀ * Bᵀ
    rw [transpose_transpose,← hr,hM]
  · rw [← SmithGauge.finish v (show (1 : Matrix (Fin n) (Fin n) L).det ≠ 0 by simp)
      (l/w) V Y U X a b,← hc]
    exact partition v M _ _ p q hmin hn ho hl hw

#print axioms matched

end
end SmithGauge.Reduction
