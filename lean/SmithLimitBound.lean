import SmithLimitNet

/-! All presentations and all bond dimensions, with one constant. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    {K : Type} [Field K] [IsAlgClosed K] (ψ : K →+* L)
    (F : (∀ x,Q x) → K)

theorem lower_rate (h : TreeIncidence owner) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : E → ℝ), (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
      ∀ H ∈ lowerBounds (supportValues owner w F),
        H ≤ rate v owner w (fun x => ψ (F x)) l + l*B := by
  let X := fun x => ψ (F x)
  have hx : X i ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hi
  obtain ⟨s,T,he,hf⟩ := generic_model owner h X i hx
  have hn : evaluate owner s T 1 i ≠ 0 := by rw [he]; exact hx
  obtain ⟨B,hB,hc⟩ := orbit v owner s T (widths_pos owner s _ _ i hn)
  refine ⟨B,hB,?_⟩
  intro w hw l hl H hH
  change H ≤ rate v owner w X l + _
  rw [rate,treeInf,← he,hf.all_inf v owner s _ T 1 (fun e => div_pos hl (hw e)) i hn,
    orbitInf,← sub_le_iff_le_add,← div_le_iff₀' hl]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨D,rfl⟩
  obtain ⟨u,hu,hd⟩ := hc D l w hl hw
  rw [he] at hu
  change u ∈ supportValues owner w (fun x => ((emb v).comp ψ) (F x)) at hu
  rw [support_same owner w F ((emb v).comp ψ)] at hu
  rw [div_le_iff₀' hl,sub_le_iff_le_add]
  exact (hH hu).trans hd

theorem bounds (h : TreeIncidence owner) (hv : DenseLengths v)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (ψ (F j)) ≤ v (ψ (F i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
      supportInf owner w F - l*B ≤ rate v owner w (fun x => ψ (F x)) l ∧
      rate v owner w (fun x => ψ (F x)) l ≤ supportInf owner w F + l*Real.log (v (ψ (F i))) := by
  obtain ⟨B,hB,hc⟩ := lower_rate v owner ψ F h i hi
  refine ⟨B,hB,?_⟩
  intro w hw l hl
  have hn : ψ (F i) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hi
  obtain ⟨u,_,_,hu,_⟩ := h.support_upper v owner w (fun x => ψ (F x)) hv hw i hn hm
  rw [support_same owner w F ψ] at hu
  refine ⟨sub_le_iff_le_add.mpr (hc w hw l hl _ (fun _ hy => csInf_le ⟨u,hu⟩ hy)),?_⟩
  have hg := h.geometric_price owner w F ψ v hv hw i hi hm l hl
  rw [treePrice_nonzero v owner _ w l (fun ha => hn (congrFun ha _)),WithBot.coe_le_coe] at hg
  exact hg

#print axioms lower_rate
#print axioms bounds

end
end SmithGauge.Limit
