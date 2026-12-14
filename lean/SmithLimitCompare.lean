import SmithLimitSlope

/-! The exact comparison reduces to one sign test at zero. This also
admits other local functions with a matching first-order statement. -/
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

theorem finite_place (h : TreeIncidence owner) (hv : DenseLengths v)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (hm : ∀ j, v (ψ (F j)) ≤ v (ψ (F i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : E → ℝ), (∀ e, 0 < w e) →
      let f := rate v owner w (fun x => ψ (F x))
      let H := supportInf owner w F
      FirstOrder f H (tangent f H) ∧ -B ≤ tangent f H ∧
        tangent f H ≤ Real.log (v (ψ (F i))) := by
  obtain ⟨B,hB,hc⟩ := bounds v owner ψ F h hv i hi hm
  refine ⟨B,hB,?_⟩
  intro w hw f H
  have hn := (map_ne_zero_iff ψ ψ.injective).mpr hi
  have hf := h.convex_rate v owner w (fun x => ψ (F x)) hv hw i hn
  obtain ⟨hd,hb⟩ := first_order hf (value v owner ψ F h hv i hi w hw)
    (a := -B) (by intro t ht; simpa [sub_eq_add_neg] using (hc w hw t ht).1)
  exact ⟨hd,hb,by
    have hu : f 1 ≤ H + 1*Real.log (v (ψ (F i))) := (hc w hw 1 zero_lt_one).2
    have hl : H + 1*tangent f H ≤ f 1 := hd.bound 1 zero_lt_one
    linarith⟩

theorem compare_iff {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (f : Ω → ℝ → ℝ) (d : Ω → ℝ) (H : ℝ) (hd : ∀ i, FirstOrder (f i) H (d i)) :
    (∀ t : ℝ, 0 < t → 0 ≤ ∑ i, μ i * (f i t-H)) ↔ 0 ≤ ∑ i, μ i*d i := by
  constructor
  · intro h
    have ht : Tendsto (fun t => ∑ i, μ i * sec (f i) H t) (𝓝[>] 0) (𝓝 (∑ i, μ i*d i)) :=
      tendsto_finsetSum univ fun i _ => (hd i).tends.const_mul (μ i)
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t hp
    simp only [sec,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    exact mul_nonneg (h t hp) (inv_nonneg.mpr (le_of_lt hp))
  · intro h t ht
    refine le_trans (mul_nonneg ht.le h) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [(hd i).bound t ht]) (hμ i)

theorem exact_zero {f : ℝ → ℝ} {H d : ℝ} (hd : FirstOrder f H d)
    (he : ∀ t, 0 < t → f t = H) : d = 0 := by
  apply tendsto_nhds_unique hd.tends
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [sec,he t ht]

#print axioms finite_place
#print axioms compare_iff
#print axioms exact_zero

end
end SmithGauge.Limit
