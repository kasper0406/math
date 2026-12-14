import GrowthSpan
import GrowthDualExact

/-! Signed bounds for a resolution of the identity by rectangular
outer products. All matrix norms in this file are Frobenius norms. -/
namespace GrowthSpread
open Matrix Module Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*} [Fintype I] [DecidableEq I] [Fintype τ]

open LinearMap in
/-- The selected vectors span a subspace of dimension at most their count. -/
theorem projection (U : Matrix I τ 𝕜) :
    ∃ H : Matrix I I 𝕜, Hᴴ = H ∧ H * H = H ∧ H * U = U ∧
      RCLike.re H.trace ≤ Fintype.card τ := by
  classical
  let b := (EuclideanSpace.basisFun I 𝕜).toBasis
  let c := (EuclideanSpace.basisFun τ 𝕜).toBasis
  let S := LinearMap.range (Matrix.toLin c b U)
  let F := S.starProjection.toLinearMap
  let H := LinearMap.toMatrix b b F
  have he : Matrix.toLin b b H = F := Matrix.toLin_toMatrix _ _ _
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [H,b,Matrix.conjTranspose_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply,RCLike.star_def,inner_conj_symm]
    exact S.starProjection_isSymmetric _ _
  · apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    exact S.isSymmetricProjection_starProjection.1
  · apply (Matrix.toLin c b).injective
    rw [Matrix.toLin_mul c b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  · have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    rw [← Matrix.trace_toLin_eq _ b,he,htr,RCLike.natCast_re]
    apply Nat.cast_le.mpr
    simpa using LinearMap.finrank_range_le (Matrix.toLin c b U)

omit [DecidableEq I] in
theorem pairing (U V : Matrix I Unit 𝕜) :
    RCLike.re (U * Vᴴ).trace ≤ ‖U‖ * ‖V‖ := by
  have h : ‖Vᴴ*U‖ = ‖(Vᴴ*U).trace‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [GrowthAlignment.rowSquare,Matrix.trace]
  rw [trace_mul_comm]
  refine (RCLike.re_le_norm _).trans ?_
  rw [← h,mul_comm]
  simpa only [Matrix.frobenius_norm_conjTranspose] using Matrix.frobenius_norm_mul Vᴴ U

/-- The reflection in the complementary space preserves norms. -/
theorem reflect (H : Matrix I I 𝕜) (ha : Hᴴ = H) (hi : H*H=H)
    (U : Matrix I Unit 𝕜) : ‖(1-(2:𝕜) • H)*U‖ = ‖U‖ := by
  let S := 1-(2:𝕜) • H
  have hs : Sᴴ*S=1 := by
    simp only [S,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_ofNat,ha,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,hi]
    rw [two_smul,two_smul]
    abel
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖S*U‖^2 = _
  rw [← GrowthDual.trace_energy,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ S U,
    hs,Matrix.one_mul,GrowthDual.trace_energy]

theorem signed_projection (H : Matrix I I 𝕜) (ha : Hᴴ = H) (hi : H*H=H)
    (U V : Matrix I Unit 𝕜) :
    RCLike.re ((1-H) * (U*Vᴴ)).trace ≤
      (‖U‖ * ‖V‖ + RCLike.re (U*Vᴴ).trace)/2 := by
  have h := pairing ((1-(2:𝕜) • H)*U) V
  rw [reflect H ha hi,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,map_sub,two_mul,map_add] at h
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,map_sub]
  linarith only [h]

variable (U V : τ → Matrix I Unit 𝕜)

theorem signed_clip (hid : ∑ t, U t * (V t)ᴴ = 1) :
    (Fintype.card I : ℝ) ≤
      ∑ t, min 1 ((‖U t‖ * ‖V t‖ + RCLike.re (U t * (V t)ᴴ).trace)/2) := by
  classical
  let p := fun t => (‖U t‖ * ‖V t‖ + RCLike.re (U t * (V t)ᴴ).trace)/2
  let J := univ.filter fun t => 1 ≤ p t
  let X : Matrix I J 𝕜 := Matrix.of fun i t => U t i ()
  obtain ⟨H,ha,hi,hx,ht⟩ := projection X
  have hu (t : τ) (h : t ∈ J) : H * U t = U t := by
    ext i a
    cases a
    exact congrArg (fun M => M i ⟨t,h⟩) hx
  have he : RCLike.re H.trace ≤ ∑ t, if 1 ≤ p t then (1:ℝ) else 0 := by
    rw [Fintype.card_coe] at ht
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using ht
  have hp (t : τ) : (if 1 ≤ p t then (1:ℝ) else 0) +
      RCLike.re ((1-H) * (U t * (V t)ᴴ)).trace ≤ min 1 (p t) := by
    split
    · next hh =>
      rw [min_eq_left hh,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
        hu t (mem_filter.mpr ⟨mem_univ t,hh⟩),sub_self, Matrix.zero_mul,trace_zero,map_zero,add_zero]
    · next hh =>
      rw [zero_add,min_eq_right (le_of_not_ge hh)]
      exact signed_projection H ha hi _ _
  have hs := sum_le_sum (s:=univ) (fun t _ => hp t)
  rw [sum_add_distrib,← map_sum,← Matrix.trace_sum,← Matrix.mul_sum,hid,Matrix.mul_one,
    Matrix.trace_sub,trace_one,map_sub,RCLike.natCast_re] at hs
  exact le_trans (by linarith only [he]) hs

theorem clip (hid : ∑ t, U t * (V t)ᴴ = 1) :
    (Fintype.card I : ℝ) ≤ ∑ t, min 1 (‖U t‖ * ‖V t‖) := by
  refine (signed_clip U V hid).trans (sum_le_sum fun t _ => min_le_min le_rfl ?_)
  linarith only [pairing (U t) (V t)]

#print axioms signed_clip
#print axioms clip
end
end GrowthSpread
