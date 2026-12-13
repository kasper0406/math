import GrowthFrame

/-! Estimates for arbitrary projections of the two dual frames and
the cyclic approximants. All rectangular norms are Frobenius norms. -/
namespace GrowthFrame
open Matrix GrowthExact GrowthAlignment
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*} [Fintype I] [Fintype τ]

theorem rect_trace (U : Matrix I τ 𝕜) :
    (U * Uᴴ).trace = ((‖U‖^2 : ℝ) : 𝕜) := by
  rw [rowSquare]
  simp [Matrix.trace, Matrix.mul_apply, RCLike.star_def,RCLike.mul_conj]

theorem rect_diff (U V : Matrix I τ 𝕜) :
    ‖U - V‖^2 = ‖U‖^2 + ‖V‖^2 - 2*RCLike.re (U * Vᴴ).trace := by
  have he : V * Uᴴ = (U * Vᴴ)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have h := congrArg RCLike.re (rect_trace (U - V))
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,rect_trace,rect_trace,he,trace_conjTranspose] at h
  simp [RCLike.star_def] at h
  linarith

theorem proj_contract (P : Matrix I I 𝕜) (hp : Pᴴ=P) (hi : P*P=P)
    (U : Matrix I τ 𝕜) : ‖P*U‖^2 ≤ ‖U‖^2 := by
  have hc : U * (P*U)ᴴ = (U * Uᴴ) * P := by
    rw [conjTranspose_mul,hp,Matrix.mul_assoc]
  have h : (U*(P*U)ᴴ).trace = ((P*U)*(P*U)ᴴ).trace := by
    rw [hc,conjTranspose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc P U Uᴴ,
      trace_mul_cycle P (U*Uᴴ) P,hi,trace_mul_comm]
  have hne := sq_nonneg ‖U - P*U‖
  rw [rect_diff,h,rect_trace,RCLike.ofReal_re] at hne
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
  (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
  (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
  (P : Matrix (ι × ι) (ι × ι) 𝕜) (hp : Pᴴ = P) (hi : P * P = P)
include hg ha hb hc hid hp hi

theorem proj_dual :
    ‖P * X g A‖^2 + ‖P * Y g B C‖^2 ≤
      2 * Fintype.card ι * RCLike.re P.trace +
      2 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  have h := (proj_contract P hp hi (X g A - Y g B C)).trans
    (defectFrame A B C g hg ha hb hc hid)
  rw [Matrix.mul_sub,rect_diff,projectFrame A B C g hg hid P hp hi,
    Matrix.trace_smul,smul_eq_mul,← RCLike.ofReal_natCast, RCLike.re_ofReal_mul] at h
  linarith

variable (Z : Matrix (ι × ι) τ 𝕜)
  (hz : ‖X g A - Z‖^2 ≤ 338 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3))
include hz

theorem proj_approx :
    ‖P*Z‖^2 ≤ 4 * Fintype.card ι * RCLike.re P.trace +
      680 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  have h1 := (proj_contract P hp hi (X g A - Z)).trans hz
  rw [Matrix.mul_sub] at h1
  have h2 := proj_dual A B C g hg ha hb hc hid P hp hi
  have h3 := norm_sub_le (P * X g A) (P * X g A - P * Z)
  rw [sub_sub_cancel] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  linarith only [h1,h2,h4,sq_nonneg ‖P * Y g B C‖,
    sq_nonneg (‖P * X g A‖ - ‖P * X g A - P * Z‖)]

/-- A projected subspace of average energy at least 8n contains
at most 2728D energy in total, with D the growth excess. -/
theorem proj_high (hl : 8 * Fintype.card ι * RCLike.re P.trace ≤
    ‖P * X g A‖^2 + ‖P * Z‖^2) :
    ‖P * X g A‖^2 + ‖P * Z‖^2 ≤ 2728 * ((∑ t, g t) - (Fintype.card ι : ℝ)^3) := by
  linarith only [hl, proj_approx A B C g hg ha hb hc hid P hp hi Z hz,
    proj_dual A B C g hg ha hb hc hid P hp hi, sq_nonneg ‖P * Y g B C‖]

#print axioms proj_dual
#print axioms proj_approx
#print axioms proj_high
end
end GrowthFrame
