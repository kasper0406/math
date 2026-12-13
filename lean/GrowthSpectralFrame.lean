import GrowthSpectral
import GrowthProjection

/-! Spectral truncation for the frames of an exact decomposition.
A single threshold on the sum controls both low projections. -/
namespace GrowthSpectral
open Matrix GrowthFrame GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*} [Fintype I] [Fintype τ]

theorem projectedTrace (P : Matrix I I 𝕜) (hp : Pᴴ=P) (hi : P*P=P)
    (U : Matrix I τ 𝕜) : RCLike.re (P * (U * Uᴴ)).trace = ‖P * U‖^2 := by
  have he := congrArg RCLike.re (rect_trace (P*U))
  rw [conjTranspose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc P U Uᴴ,
    trace_mul_cycle P (U*Uᴴ) P,hi,RCLike.ofReal_re] at he
  exact he

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
  (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
  (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
  (U : Matrix (ι × ι) τ 𝕜)
  (hu : ‖X g A - U‖^2 ≤ 338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
include hg ha hb hc hid hu

/-- At threshold 4n the positive excess of the approximant covariance
has trace at most 680D. -/
theorem approxExcess :
    RCLike.re (excess (posSemidef_self_mul_conjTranspose U)
      (4 * Fintype.card ι)).trace ≤ 680 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  apply trace_excess_le
  intro P hp hi
  rw [projectedTrace P hp hi U]
  exact proj_approx A B C g hg ha hb hc hid P hp hi U hu

theorem approxCovariance :
    ∃ E : Matrix (ι × ι) (ι × ι) 𝕜,
      E.PosSemidef ∧ (U * Uᴴ - E).PosSemidef ∧
      (((4 * Fintype.card ι : ℝ) : 𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) +
        E - U * Uᴴ).PosSemidef ∧
      RCLike.re E.trace ≤ 680 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  have hz := posSemidef_self_mul_conjTranspose U
  let c : ℝ := 4 * Fintype.card ι
  exact ⟨excess hz c,excess_psd hz c,sub_excess_psd hz c (by unfold c; positivity),
    cap_psd hz c,approxExcess A B C g hg ha hb hc hid U hu⟩

/-- The same high subspace for X and U contains at most 2728D of
their combined mass. Both complementary covariances are bounded by 8n. -/
theorem highLow :
    ∃ P : Matrix (ι × ι) (ι × ι) 𝕜,
      Pᴴ = P ∧ P*P = P ∧
      ‖P * X g A‖^2 + ‖P * U‖^2 ≤ 2728 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) ∧
      let Q := 1-P
      let c := ((8 * Fintype.card ι : ℝ) : 𝕜)
      (c • (1 : Matrix (ι × ι) (ι × ι) 𝕜) - Q * (X g A * (X g A)ᴴ) * Q).PosSemidef ∧
      (c • (1 : Matrix (ι × ι) (ι × ι) 𝕜) - Q * (U * Uᴴ) * Q).PosSemidef := by
  have hX := posSemidef_self_mul_conjTranspose (X g A)
  have hU := posSemidef_self_mul_conjTranspose U
  have hZ := hX.add hU
  let c : ℝ := 8 * Fintype.card ι
  have hp := high_adj hZ c
  have hi := high_idem hZ c
  have he := high_energy hZ c
  rw [Matrix.mul_add, trace_add, map_add, projectedTrace _ hp hi, projectedTrace _ hp hi] at he
  exact ⟨high hZ c,hp,hi,proj_high A B C g hg ha hb hc hid _ hp hi U hu he,
    splitCap hX c hU _ (low_adj hZ c) (low_cap_one hZ c (by unfold c; positivity))⟩

#print axioms projectedTrace
#print axioms approxExcess
#print axioms approxCovariance
#print axioms highLow
end
end GrowthSpectral
