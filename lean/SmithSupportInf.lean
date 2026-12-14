import SmithSupport

/-! A field-dependent geometric bound given solely by supports and
real scores. No valued or representation-theoretic data in its definition. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

open Filter Topology
variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable (w : E → ℝ) (F : (∀ x,Q x) → K)

def supportValues : Set ℝ :=
  {u | ∃ (s : E → ℕ) (S : Tables K owner s Q) (z : Scores s) (m : V → ℝ),
    evaluate owner s S 1 = F ∧ Covered owner s S z m ∧ dualCost s w z m = u}

def supportInf := sInf (supportValues owner w F)

theorem TreeIncidence.support_exists (h : TreeIncidence owner) :
    (supportValues owner w F).Nonempty := by
  obtain ⟨x⟩ := h.inhabited
  exact ⟨_,_,_,0,0,h.evaluate_indicator owner F x,by intro i j _; simp,rfl⟩

theorem TreeIncidence.support_upper (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (F j) ≤ v (F i)) :
    ∃ L, Tendsto (rate v owner w F) (𝓝[>] 0) (𝓝 L) ∧
      (∀ l, 0 < l → rate v owner w F l ≤ L + l * Real.log (v (F i))) ∧
      L ∈ lowerBounds (supportValues owner w F) ∧ L ≤ supportInf owner w F := by
  obtain ⟨L,hb,ht⟩ := h.local_limit v owner w F hv hw i hi hm
  have hd : L ∈ lowerBounds (supportValues owner w F) := by
    rintro u ⟨s,S,z,m,he,hc,rfl⟩
    have hu : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hf := (hu.mul_const (∑ x, vertex v (S x))).const_add (dualCost s w z m)
    rw [zero_mul,add_zero] at hf
    apply le_of_tendsto_of_tendsto ht hf
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact hc.rate_bound v owner s S w z m hv h hw F i hi he l hl
  exact ⟨L,ht,hb,hd,le_csInf (h.support_exists owner w F) hd⟩

theorem TreeIncidence.support_price (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (F j) ≤ v (F i))
    (l : ℝ) (hl : 0 < l) :
    treePrice v owner F w l ≤ ↑(supportInf owner w F + l * Real.log (v (F i))) := by
  obtain ⟨L,_,hL,_,hu⟩ := h.support_upper v owner w F hv hw i hi hm
  rw [treePrice_nonzero v owner F w l (fun he => hi (congrFun he _)),WithBot.coe_le_coe]
  exact (hL l hl).trans (add_le_add_left hu _)

theorem TreeIncidence.support_nonneg (h : TreeIncidence owner) (hv : DenseLengths v)
    (hw : ∀ e, 0 < w e) (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (F j) ≤ v (F i)) :
    0 ≤ supportInf owner w F := by
  choose D hd using h.cuts
  have hu := h.support_price v owner w F hv hw i hi hm 1 zero_lt_one
  have he := (h.envelope v owner F w 1 D hd hw zero_lt_one i hi hm).1.trans hu
  rw [WithBot.coe_le_coe] at he
  linarith

end
end SmithGauge
