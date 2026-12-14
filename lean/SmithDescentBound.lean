import SmithDescentCost

/-! A bounded formula for projecting products yields a dimension-free
comparison of the intrinsic infima over all network representations. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K L V E : Type} [Field K] [Field L] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0} {φ : K →+* L}
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type}
variable [∀ x,Fintype (Q x)] (p : E → ℝ)

theorem Recipe.bound (R : Recipe v w φ V E) (h : TreeIncidence owner)
    (hp : ∀ e, 0 < p e) (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    treeInf v owner p F ≤ treeInf w owner p (fun x => φ (F x)) + R.tax p := by
  obtain ⟨s,T,M,he,hf,hu⟩ := h.realize_inf w owner p (fun x => φ (F x)) hp i
    ((map_ne_zero_iff φ φ.injective).mpr hi)
  have hn : evaluate owner s T M i ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff φ φ.injective).mpr hi
  have hw := widths_pos owner s T M i hn
  rw [hu,← sub_le_iff_le_add]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨G,rfl⟩
  obtain ⟨X,d,μ,hx⟩ := prepared_exists w owner s p T M (nonzero_data _ _ _ _ i hn).1
    (fun e => (FullCuts.invertible _ _ _ _ hf hw e).1) hw G
  obtain ⟨H,c,-,hd,-,hc⟩ := hx.data
  let S := move owner s T H
  have he' : evaluate owner s S (diagBonds _ d) = fun x => φ (F x) := by
    rw [← hd,← he]
    exact funext (evaluate_gauge owner s T M H)
  have hk : evaluate owner (fun e => s e * R.m) (R.S owner s S) (diagBonds _ (R.D s d)) = F := by
    funext a
    rw [R.project _ _ _ _ h,he',R.left]
  apply sub_le_iff_le_add.mpr
  refine (treeInf_le_cost v _ _ p _ _ F hp i hi hk).trans ?_
  have hb := R.compare owner s S d p hp i (by rw [hk]; exact hi)
  rw [← hd,show S = move owner s T H from rfl, cost_mul,one_mul,hc] at hb
  exact hb

theorem scalar_le (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (hφ : ∀ x,w (φ x) = v x) (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    treeInf w owner p (fun x => φ (F x)) ≤ treeInf v owner p F := by
  obtain ⟨s,T,M,he,hf,hu⟩ := h.realize_inf v owner p F hp i hi
  rw [hu,FullCuts.all_map owner s p T M F w φ hf hp i hi he]
  exact infimum_le v w φ hφ owner s p T M
    (cost_bddBelow w owner s p _ _ hp i (by
      rw [map_evaluate,he]
      exact (map_ne_zero_iff φ φ.injective).mpr hi))

#print axioms Recipe.bound
#print axioms scalar_le
end
end SmithGauge.Descent
