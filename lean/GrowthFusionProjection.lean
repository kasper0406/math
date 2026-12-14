import GrowthSpan
import GrowthSharedTrade

/-! Partial Frobenius norms of a column-space projector. -/
namespace GrowthFusion
open Matrix Module Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H I J : Type} [RCLike 𝕜] [Fintype H] [Fintype I] [Fintype J]

open LinearMap in
theorem projector (A : Matrix I J 𝕜) :
    ∃ P : Matrix I I 𝕜, Pᴴ=P ∧ P*P=P ∧ P * A = A ∧ ‖P‖^2 = (A.rank : ℝ) := by
  classical
  let b := (EuclideanSpace.basisFun I 𝕜).toBasis
  let c := (EuclideanSpace.basisFun J 𝕜).toBasis
  let S := LinearMap.range (Matrix.toLin c b A)
  let F := S.starProjection.toLinearMap
  let P := LinearMap.toMatrix b b F
  have he : Matrix.toLin b b P = F := Matrix.toLin_toMatrix _ _ _
  have ha : Pᴴ=P := by
    ext i j
    simp only [P,b,Matrix.conjTranspose_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply,RCLike.star_def,inner_conj_symm]
    exact S.starProjection_isSymmetric _ _
  have hi : P*P=P := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    exact S.isSymmetricProjection_starProjection.1
  refine ⟨P,ha,hi,?_,?_⟩
  · apply (Matrix.toLin c b).injective
    rw [Matrix.toLin_mul c b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  · have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    rw [GrowthSpan.projection_norm_sq _ ha hi,← Matrix.trace_toLin_eq _ b,
      he,htr,RCLike.natCast_re,Matrix.rank_eq_finrank_range_toLin A b c]

theorem support (A : Matrix I J 𝕜) :
    ∃ P : Matrix I I 𝕜, P * A = A ∧ ‖P‖^2 = (A.rank : ℝ) := by
  obtain ⟨P,_,_,hp,hn⟩ := projector A
  exact ⟨P,hp,hn⟩

def block (P : Matrix (H × I) J 𝕜) (h : H) : Matrix I J 𝕜 :=
  Matrix.of fun i j => P (h,i) j

theorem block_energy (P : Matrix (H × I) J 𝕜) :
    ∑ h, ‖block P h‖^2 = ‖P‖^2 := by
  simp only [GrowthAlignment.rowSquare,Fintype.sum_prod_type,block,Matrix.of_apply]

/-- A common lower bound on all products, in terms of mixed moments. -/
theorem moments (d w : H → ℝ) (hd : ∀ h, 0 ≤ d h) (hw : ∀ h, 0 ≤ w h)
    (S G k : ℝ) (hs : 0 ≤ S) (hg : 0 ≤ G) (hk : 0 ≤ k)
    (he : ∀ h, S ≤ d h * w h) (hu : ∑ h, d h ^ 2 ≤ k) (hv : ∑ h, w h ≤ G) :
    Real.sqrt (Fintype.card H) * Fintype.card H * S ≤ Real.sqrt k * G := by
  let M := (Fintype.card H : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have h1 : M * Real.sqrt S ≤ ∑ h, Real.sqrt (d h) * Real.sqrt (w h) := by
    have hh : M * Real.sqrt S = ∑ _ : H, Real.sqrt S := by simp [M]
    rw [hh]
    exact sum_le_sum fun h _ => by rw [← Real.sqrt_mul (hd h)]; exact Real.sqrt_le_sqrt (he h)
  have h2 : M^2 * S ≤ (∑ h, d h) * G := by
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt (d h)) (fun h => Real.sqrt (w h))
    simp only [Real.sq_sqrt (hd _),Real.sq_sqrt (hw _)] at ht
    rw [← Real.sq_sqrt hs,← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans
      (ht.trans (mul_le_mul_of_nonneg_left hv (sum_nonneg fun h _ => hd h)))
  have h3 : ∑ h, d h ≤ Real.sqrt M * Real.sqrt k := by
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : H => (1:ℝ)) d
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hk]
    exact ht.trans (mul_le_mul_of_nonneg_left hu hM)
  change Real.sqrt M * M * S ≤ _
  rcases hM.eq_or_lt with h|h
  · rw [← h]; simp; positivity
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
  calc
    _ = M^2*S := by rw [← mul_assoc,← mul_assoc,← sq,Real.sq_sqrt hM,sq]
    _ ≤ _ := h2.trans ((mul_le_mul_of_nonneg_right h3 hg).trans_eq (mul_assoc _ _ _))

#print axioms support
#print axioms moments
end
end GrowthFusion
