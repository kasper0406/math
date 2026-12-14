import GrowthFraction

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u : τ → I → 𝕜)
open Submodule
local notation "N" => (Fintype.card I : ℝ)

def space (s : Finset τ) := Submodule.span 𝕜 (u '' (s : Set τ))
def dim (s : Finset τ) : ℝ := Module.finrank 𝕜 (space u s)

omit [DecidableEq I] [Fintype τ] in
theorem submod (s t : Finset τ) :
    dim u (s ∪ t)+dim u (s ∩ t) ≤ dim u s+dim u t := by
  have he : space u (s∪t) = space u s ⊔ space u t := by
    simp [space,Set.image_union,Submodule.span_union]
  have hi : space u (s∩t) ≤ space u s ⊓ space u t :=
    le_inf (Submodule.span_mono (Set.image_mono (by simp))) (Submodule.span_mono
      (Set.image_mono (by simp)))
  unfold dim
  rw [he]
  exact_mod_cast (Nat.add_le_add_left (Submodule.finrank_mono hi) _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq (space u s) (space u t))

omit [DecidableEq I] [Fintype τ] [DecidableEq τ] [Fintype I] in
theorem card (s : Finset τ) : dim u s ≤ (s.card:ℝ) := by
  let X := of fun i (t : s) => u t.val i
  have he : Set.range X.col = u '' (s : Set τ) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,h,he⟩ => ⟨⟨i,h⟩,he⟩⟩
  have ht := rank_le_card_width X
  rw [rank_eq_finrank_span_cols,he,Fintype.card_coe] at ht
  exact Nat.cast_le.mpr ht

omit [Fintype τ] [DecidableEq τ] in
open LinearMap in
theorem kernel (s : Finset τ) :
    ∃ P : Matrix I I 𝕜, Pᴴ=P ∧ P*P=P ∧ RCLike.re P.trace = N-dim u s ∧
      ∀ t ∈ s, P *ᵥ u t = 0 := by
  classical
  let X := of fun i (t : s) => u t.val i
  have he : Set.range X.col = u '' (s : Set τ) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,h,he⟩ => ⟨⟨i,h⟩,he⟩⟩
  let b := (EuclideanSpace.basisFun I 𝕜).toBasis
  let c := (EuclideanSpace.basisFun s 𝕜).toBasis
  let S := LinearMap.range (Matrix.toLin c b X)
  let F := S.starProjection.toLinearMap
  let H := LinearMap.toMatrix b b F
  have hf : Matrix.toLin b b H = F := Matrix.toLin_toMatrix _ _ _
  have ha : Hᴴ = H := by
    ext i j
    simp only [H,b,conjTranspose_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply,RCLike.star_def,inner_conj_symm]
    exact S.starProjection_isSymmetric _ _
  have hi : H*H=H := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,hf]
    exact S.isSymmetricProjection_starProjection.1
  have hu : H*X=X := by
    apply (Matrix.toLin c b).injective
    rw [Matrix.toLin_mul c b b,hf]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  refine ⟨1-H,by simp [ha],?_,?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  · have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    rw [trace_sub,map_sub,Matrix.trace_one,RCLike.natCast_re,← Matrix.trace_toLin_eq _ b,
      hf,htr,RCLike.natCast_re]
    unfold S
    rw [← rank_eq_finrank_range_toLin X b c,rank_eq_finrank_span_cols,he]
    rfl
  · intro t h
    funext i
    have hh : (1-H)*X=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hu,sub_self]
    exact congrArg (fun M => M i ⟨t,h⟩) hh

#print axioms kernel
#print axioms submod

end
end GrowthFraction
