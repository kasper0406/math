import SmithAdelicCompare

/-! Passing from finite competitor data to local infima. No normalization
of the weights beyond positivity of their sum is needed. -/
namespace SmithGauge.Adelic
open Finset SmithVariation
open scoped NNReal
noncomputable section

variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q)
    (w : E → ℝ) (F : (∀ x,Q x) → K)


def Admits (l : ℝ) (P : Ω → ℝ) : Prop :=
  ∃ (s : E → ℕ) (S : Tables K owner s Q) (z : Scores s) (m : V → ℝ)
    (A : V → Ω → ℝ) (X : E → Ω → ℕ → ℝ) (L : E → ℕ → ℝ),
    evaluate owner s S 1 = F ∧ Covered owner s S z m ∧
    (∀ i, -m i ≤ ∑ v, μ v * A i v) ∧ (∀ e, ListOf s z e (L e)) ∧
    (∀ e, Prefix (s e) μ (X e) (L e)) ∧ (∀ v, invoice s w l A X v ≤ P v)

variable (l : ℝ) (P : Ω → ℝ)

omit [∀ x, Fintype (Q x)] in
theorem Admits.lower (hp : Admits μ owner w F l P)
    (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) (i : ∀ x,Q x) (hi : F i ≠ 0)
    {H : ℝ} (hH : H ∈ lowerBounds (supportValues owner w F)) :
    0 ≤ ∑ v, μ v * (P v - H) := by
  obtain ⟨s,S,z,m,A,X,L,he,hc,hv,ho,hx,hb⟩ := hp
  exact (compare μ owner s S w F z m l A X L hμ hs hw hl i hi he hc hv ho hx hH).trans
    (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (hb v) _) (hμ v))

omit [∀ x, Fintype (Q x)] in
theorem approximate (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) (i : ∀ x,Q x) (hi : F i ≠ 0)
    {H : ℝ} (hH : H ∈ lowerBounds (supportValues owner w F))
    (ha : ∀ ε : ℝ, 0 < ε → Admits μ owner w F l (fun v => P v + ε)) :
    0 ≤ ∑ v, μ v * (P v - H) := by
  by_contra! h
  let R := ∑ v, μ v * (P v - H)
  let ε := -R / (2 * ∑ v, μ v)
  have he : 0 < ε := div_pos (neg_pos.mpr h) (by positivity)
  have ht := (ha ε he).lower μ owner w F l _ hμ hs hw hl i hi hH
  have hh (v) : P v + ε - H = P v - H + ε := by ring
  simp only [hh,mul_add,sum_add_distrib,← sum_mul] at ht
  have hε : (∑ v, μ v)*ε = -R/2 := by unfold ε; field_simp
  change 0 ≤ R + (∑ v, μ v)*ε at ht
  change R < 0 at h
  linarith

omit [∀ x, Fintype (Q x)] in
theorem infima (hμ : ∀ v, 0 ≤ μ v) (hs : 0 < ∑ v, μ v)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) (i : ∀ x,Q x) (hi : F i ≠ 0)
    {H : ℝ} (hH : H ∈ lowerBounds (supportValues owner w F))
    (C : Ω → Set ℝ) (hc : ∀ v, (C v).Nonempty)
    (ha : ∀ Y : Ω → ℝ, (∀ v, Y v ∈ C v) → Admits μ owner w F l Y) :
    0 ≤ ∑ v, μ v * (sInf (C v) - H) := by
  apply approximate μ owner w F l _ hμ hs hw hl i hi hH
  intro ε he
  choose Y hy hu using fun v => exists_lt_of_csInf_lt (hc v)
    (lt_add_of_pos_right (sInf (C v)) he)
  obtain ⟨s,S,z,m,A,X,L,hh,hcov,hv,ho,hx,hb⟩ := ha Y hy
  exact ⟨s,S,z,m,A,X,L,hh,hcov,hv,ho,hx,fun v => (hb v).trans (hu v).le⟩

end
end SmithGauge.Adelic
