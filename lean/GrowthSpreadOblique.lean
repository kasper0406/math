import GrowthSpread

/-! A rank surplus controls how far the diagonal of an oblique
projection may deviate from the interval [0,1]. -/
namespace GrowthSpread
open Matrix Module Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]

open LinearMap in
theorem range_projection (K : Matrix I I 𝕜) (hk : K*K=K) :
    ∃ H : Matrix I I 𝕜, H*K=K ∧ ‖H‖^2 = RCLike.re K.trace := by
  let b := (EuclideanSpace.basisFun I 𝕜).toBasis
  let S := LinearMap.range (Matrix.toLin b b K)
  let F := S.starProjection.toLinearMap
  let H := LinearMap.toMatrix b b F
  have he : Matrix.toLin b b H = F := Matrix.toLin_toMatrix _ _ _
  have ha : Hᴴ=H := by
    ext i j
    simp only [H,b,Matrix.conjTranspose_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply,RCLike.star_def,inner_conj_symm]
    exact S.starProjection_isSymmetric _ _
  have hi : H*H=H := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    exact S.isSymmetricProjection_starProjection.1
  refine ⟨H,?_,?_⟩
  · apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  · have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    have hid : IsIdempotentElem (Matrix.toLin b b K) := by
      change ((Matrix.toLin b b K) ∘ₗ (Matrix.toLin b b K)) = _
      rw [← Matrix.toLin_mul b b b,hk]
    rw [GrowthSpan.projection_norm_sq _ ha hi,← Matrix.trace_toLin_eq _ b,
      ← Matrix.trace_toLin_eq K b,he,htr,hid.isProj_range.trace]

theorem diag_l1 (K : Matrix I I 𝕜) (hk : K*K=K) :
    (∑ i, |RCLike.re (K i i)|)^2 ≤ RCLike.re K.trace * ‖K‖^2 := by
  obtain ⟨H,hf,ht⟩ := range_projection K hk
  let D : Matrix I I 𝕜 := diagonal fun i => if 0 ≤ RCLike.re (K i i) then 1 else -1
  have he : RCLike.re (D * K).trace = ∑ i, |RCLike.re (K i i)| := by
    rw [Matrix.trace,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ RCLike.re (K i i)
    · simp [D,h,abs_of_nonneg h]
    · simp [D,h,abs_of_neg (lt_of_not_ge h)]
  have hn : ‖D * H‖ = ‖H‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ RCLike.re (K i i) <;> simp [D,h]
  have h := GrowthCut.trace_bound (D*H) K
  rw [Matrix.mul_assoc,hf,he,hn] at h
  rw [← ht,← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2

def clipped (P : Matrix I I 𝕜) : ℝ := ∑ i, min 1 (max 0 (RCLike.re (P i i)))

theorem oblique (P : Matrix I I 𝕜) (hp : P*P=P) :
    4 * (RCLike.re P.trace - clipped P) * ((Fintype.card I : ℝ) - clipped P) ≤
      ((Fintype.card I : ℝ) - RCLike.re P.trace) * (‖P‖^2 - RCLike.re P.trace) := by
  let K := 1-P
  have hk : K*K=K := by
    rw [show K = 1-P from rfl,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,hp,sub_self,sub_zero]
  have ht : RCLike.re K.trace = (Fintype.card I : ℝ) - RCLike.re P.trace := by
    rw [show K = 1-P from rfl,trace_sub,map_sub,trace_one,RCLike.natCast_re]
  have hn : ‖K‖^2 = (Fintype.card I : ℝ) + ‖P‖^2 - 2*RCLike.re P.trace := by
    rw [show K = 1-P from rfl,GrowthFrame.rect_diff,
      GrowthSpan.projection_norm_sq _ conjTranspose_one (Matrix.one_mul _),trace_one,
      RCLike.natCast_re,Matrix.one_mul,trace_conjTranspose,RCLike.star_def,RCLike.conj_re]
  have hh : (Fintype.card I : ℝ) + RCLike.re P.trace - 2 * clipped P ≤
      ∑ i, |RCLike.re (K i i)| := by
    rw [show (Fintype.card I : ℝ) = ∑ _ : I, (1:ℝ) by simp,Matrix.trace,map_sum,
      clipped,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    simp only [K,Matrix.sub_apply,Matrix.one_apply_eq,map_sub,RCLike.one_re,diag_apply]
    generalize RCLike.re (P i i) = x
    rcases le_total x 0 with h|h
    · rw [max_eq_left h,min_eq_right zero_le_one]
      linarith only [h,le_abs_self (1-x)]
    rw [max_eq_right h]
    rcases le_total x 1 with h|h
    · rw [min_eq_right h]; linarith only [le_abs_self (1-x)]
    · rw [min_eq_left h]; linarith only [neg_le_abs (1-x)]
  have he := diag_l1 K hk
  rw [ht,hn] at he
  by_cases hx : 0 ≤ (Fintype.card I : ℝ) + RCLike.re P.trace - 2 * clipped P
  · linarith only [he,pow_le_pow_left₀ hx hh 2]
  · have hc : clipped P ≤ Fintype.card I := by
      simpa only [clipped,sum_const,card_univ,nsmul_eq_mul,mul_one] using
        sum_le_sum (s:=univ) (fun i => fun _ => min_le_left (1:ℝ) (max 0 (RCLike.re (P i i))))
    have hx' : (Fintype.card I : ℝ) + RCLike.re P.trace - 2 * clipped P ≥
        -((Fintype.card I : ℝ) - RCLike.re P.trace) := by linarith only [hc]
    have hy : (Fintype.card I : ℝ) - RCLike.re P.trace ≤ ∑ i, |RCLike.re (K i i)| := by
      rw [← ht,Matrix.trace,map_sum]
      exact sum_le_sum fun i _ => le_abs_self _
    have hz := pow_le_pow_left₀ (by linarith only [hx] :
      0 ≤ -((Fintype.card I : ℝ) + RCLike.re P.trace - 2 * clipped P))
      (show -((Fintype.card I : ℝ) + RCLike.re P.trace - 2 * clipped P) ≤
        ∑ i, |RCLike.re (K i i)| by linarith only [hy,hx']) 2
    linarith only [he,hz]

#print axioms oblique
end
end GrowthSpread
