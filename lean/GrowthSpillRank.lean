import GrowthSpillClip

/-! A rank bound for arbitrary approximants, even of different ranks.
The projection is the one used in GrowthSpreadNext.trace_rank. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

open Module

variable {J : Type} [Fintype J] [DecidableEq J]

theorem rank_add (A B : Matrix J J 𝕜) :
    (A+B).rank ≤ A.rank+B.rank := by
  let b := Pi.basisFun 𝕜 J
  rw [rank_eq_finrank_range_toLin _ b b,rank_eq_finrank_range_toLin A b b,
    rank_eq_finrank_range_toLin B b b,map_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype τ] in
theorem rank_sum (A : τ → Matrix J J 𝕜) (s : Finset τ) :
    (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

open LinearMap in
theorem image_proj (K : Matrix J J 𝕜) :
    ∃ H : Matrix J J 𝕜, Hᴴ=H ∧ H*H=H ∧ H*K=K ∧ ‖H‖^2 = (K.rank:ℝ) := by
  let b := (EuclideanSpace.basisFun J 𝕜).toBasis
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
  have hu : H*K=K := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  have hn : ‖H‖^2 = (K.rank:ℝ) := by
    have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    rw [GrowthSpan.projection_norm_sq _ ha hi,← Matrix.trace_toLin_eq _ b,
      he,htr,RCLike.natCast_re,Matrix.rank_eq_finrank_range_toLin K b b]
  exact ⟨H,ha,hi,hu,hn⟩

theorem trace_test (P Q H : W) (hp : ProjW P) (hq : ProjW Q) (hh : ProjW H) :
    RCLike.re (H*(P*Q)).trace ≤ ‖H‖^2 := by
  have he : (H*(P*Q)).trace = ((Q*H)*(P*H)ᴴ).trace := by
    rw [conjTranspose_mul,hh.1,hp.1,← Matrix.mul_assoc (Q*H),
      Matrix.mul_assoc Q H H,hh.2,Matrix.mul_assoc Q H P,trace_mul_comm Q,Matrix.mul_assoc]
  rw [he,sq]
  exact (rectBound _ _).trans (mul_le_mul (GrowthCut.contract Q H hq.1 hq.2).1
    (GrowthCut.contract P H hp.1 hp.2).1 (norm_nonneg _) (norm_nonneg _))

theorem piece_rank (A B C : M) : (piece A B C).rank ≤ C.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

#print axioms rank_sum
#print axioms image_proj
#print axioms trace_test

end
end GrowthSpill
