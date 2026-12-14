import SmithScaleGauge
import Mathlib.Analysis.Convex.Function

/-! Convexity for the infimum over all presentations of a physical
tensor. One valued extension realizes both end gauges and the path. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra

variable (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (F : (∀ x,Q x) → K)

def rate (l : ℝ) := l * treeInf v owner (fun e => l/w e) F

theorem FullCuts.convex_rate (h : FullCuts owner r T M) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : evaluate owner r T M i ≠ 0) :
    ConvexOn ℝ (Set.Ioi 0) (rate v owner w (evaluate owner r T M)) := by
  let S := mapTables (emb v) owner r T
  let N := mapBonds (emb v) r M
  have hr := widths_pos owner r T M i hi
  have ht : evaluate owner r S N i ≠ 0 := by
    unfold S N
    rw [map_evaluate]
    exact (map_ne_zero_iff (emb v) (emb v).injective).mpr hi
  have hu := (nonzero_data owner r S N i ht).1
  have hn := h.map owner r T M (emb v)
  have hm (e) := (hn.invertible owner r S N hr e).1
  have hmin (z : ℝ) (hz : 0 < z) :
      IsLeast (Set.range (cost (norm v) owner r (fun e => z / w e) S N))
        (treeInf v owner (fun e => z / w e) (evaluate owner r T M)) := by
    have hp (e) := div_pos hz (hw e)
    rw [treeInf,h.all_inf v owner r _ T M hp i hi]
    exact h.attain v owner r _ T M hp hr i hi
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul,rate]
  have hl : 0 < a*x + b*y := by
    rcases ha.eq_or_lt with h0 | h0
    · have h1 : b = 1 := by linarith
      rw [← h0,h1,zero_mul,zero_add,one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 hx) (mul_nonneg hb hy.le)
  obtain ⟨G,hG⟩ := (hmin x hx).1
  obtain ⟨H,hH⟩ := (hmin y hy).1
  obtain ⟨B,hB⟩ := scale_cost (norm v) owner r S N hu hm w hw hr ha hb hab hx hy hl rfl
    (all_lengths v hv) G H
  rw [← hG,← hH]
  exact (mul_le_mul_of_nonneg_left ((hmin _ hl).2 ⟨B,rfl⟩) hl.le).trans hB

theorem TreeIncidence.convex_rate (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ConvexOn ℝ (Set.Ioi 0) (rate v owner w F) := by
  obtain ⟨s,S,N,he,hf⟩ := h.minimal v owner F i hi
  subst F
  exact hf.convex_rate v owner s S N w hv hw i hi

end
end SmithGauge
