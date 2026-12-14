import GrowthCut

/-! A dictionary with bounded pairwise coherence and Bessel constant. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

structure Frame (D : τ → Matrix ι ι ℂ) (μ m : ℝ) : Prop where
  nonneg : 0 ≤ μ
  unit : ∀ t, ‖D t‖ ≤ 1
  pair : ∀ t s, t ≠ s → ‖((D t)ᴴ * D s).trace‖ ≤ μ
  bessel : ∀ Z : Matrix ι ι ℂ, ∑ t, ‖((D t)ᴴ * Z).trace‖^2 ≤ m * ‖Z‖^2

theorem pairing (D E H A B C : M) :
    ((term D E H)ᴴ * term A B C).trace =
      (Dᴴ*A).trace * ((Eᴴ*B).trace * (Hᴴ*C).trace) := by
  rw [trace_mul_comm,GrowthCut.term_pair,trace_mul_comm A,trace_mul_comm B,trace_mul_comm C]

theorem trace_bound (X Y : M) : ‖(Xᴴ * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  classical
  let z := (Xᴴ * Y).trace
  have h := GrowthCut.trace_bound (star z • Xᴴ) Y
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, norm_smul, norm_star,
    frobenius_norm_conjTranspose] at h
  change RCLike.re (star z * z) ≤ _ at h
  rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re] at h
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with he | hp
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

#print axioms pairing
#print axioms trace_bound
end
end GrowthBasis.Dual
