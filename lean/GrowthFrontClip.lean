import GrowthFrontStep

/-! Spectral clipping compatible with deleting prescribed labels. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext GrowthDual GrowthRepair Finset Module
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

open LinearMap in
theorem remove (Q : Matrix I I 𝕜) (hq : Q*Q=Q) (F : Matrix I J 𝕜) :
    ∃ P : Matrix I I 𝕜, Pᴴ=P ∧ P*P=P ∧ P*Q=P ∧ P*F=0 ∧
      RCLike.re Q.trace - Fintype.card J ≤ RCLike.re P.trace := by
  classical
  let b := (EuclideanSpace.basisFun I 𝕜).toBasis
  let a := (EuclideanSpace.basisFun J 𝕜).toBasis
  let U := LinearMap.range (Matrix.toLin b b (1-Q))
  let V := LinearMap.range (Matrix.toLin a b F)
  let S := U ⊔ V
  let H := LinearMap.toMatrix b b S.starProjection.toLinearMap
  have he : Matrix.toLin b b H = S.starProjection.toLinearMap := Matrix.toLin_toMatrix _ _ _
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
  have hu : H*(1-Q)=(1-Q) := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr
      (show (Matrix.toLin b b (1-Q)) x ∈ S from
        (show U ≤ S from le_sup_left) (LinearMap.mem_range_self _ x))
  have hv : H*F=F := by
    apply (Matrix.toLin a b).injective
    rw [Matrix.toLin_mul a b b,he]
    apply LinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr
      (show (Matrix.toLin a b F) x ∈ S from
        (show V ≤ S from le_sup_right) (LinearMap.mem_range_self _ x))
  refine ⟨1-H,by rw [conjTranspose_sub,conjTranspose_one,ha],?_,?_,?_,?_⟩
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hi,sub_self,sub_zero]
  · have hh : (1-H)*(1-Q) = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hu,sub_self]
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hh
    exact hh.symm
  · rw [Matrix.sub_mul,Matrix.one_mul,hv,sub_self]
  · have hk : IsIdempotentElem (Matrix.toLin b b (1-Q)) := by
      change ((Matrix.toLin b b (1-Q)) ∘ₗ Matrix.toLin b b (1-Q)) = _
      rw [← Matrix.toLin_mul b b b,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
        hq,sub_self,sub_zero]
    have htr := S.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    have hh : RCLike.re H.trace = (finrank 𝕜 S:ℝ) := by
      rw [← Matrix.trace_toLin_eq _ b,he,htr,RCLike.natCast_re]
    have hU : (Fintype.card I:ℝ) - RCLike.re Q.trace = (finrank 𝕜 U:ℝ) := by
      rw [← RCLike.natCast_re (K:=𝕜),← Matrix.trace_one,← map_sub,← trace_sub,
        ← Matrix.trace_toLin_eq _ b,hk.isProj_range.trace,RCLike.natCast_re]
    have hV : finrank 𝕜 V ≤ Fintype.card J := by
      rw [← Matrix.rank_eq_finrank_range_toLin F b a]
      exact F.rank_le_card_width
    have hs : finrank 𝕜 S ≤ finrank 𝕜 U + Fintype.card J :=
      (Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add_left hV _)
    rw [trace_sub,map_sub,Matrix.trace_one,RCLike.natCast_re,hh]
    have hs' : (finrank 𝕜 S : ℝ) ≤ finrank 𝕜 U + (Fintype.card J : ℝ) := by exact_mod_cast hs
    linarith

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)

def corr (D E : M) : ℝ := ‖(Dᴴ*unitFactor E).trace‖

def Bounded (P : U) (k : ℝ) : Prop :=
  ∀ D : M, applyP P D = D → ‖D‖ ≤ 1 →
    ∑ t, growth (A t) (B t) (C t) * (corr D (A t))^2 ≤ k

theorem clip_bound (P Q : U) (hq : Qᴴ=Q) (he : P*Q=P) (hp : Pᴴ=P)
    {k : ℝ} (hk : 0 ≤ k) (hc : GrowthLow.Cap k (Q*factors A B C)) :
    Bounded A B C P k := by
  intro D hd hn
  have hpq : Q*P=P := by simpa only [conjTranspose_mul,hp,hq] using congrArg conjTranspose he
  have hv : P * GrowthSpreadNext.vec D = GrowthSpreadNext.vec D := by
    rw [show P * GrowthSpreadNext.vec D = GrowthSpreadNext.vec (applyP P D) by ext; rfl,hd]
  have hw : (GrowthSpreadNext.vec D)ᴴ * Q = (GrowthSpreadNext.vec D)ᴴ := by
    have hu : Q * GrowthSpreadNext.vec D = GrowthSpreadNext.vec D := by
      conv_lhs => rhs; rw [← hv]
      rw [← Matrix.mul_assoc,hpq,hv]
    simpa only [conjTranspose_mul,hq] using congrArg conjTranspose hu
  have h := GrowthLow.rightAction hc (GrowthSpreadNext.vec D)ᴴ
  rw [← Matrix.mul_assoc,hw,frobenius_norm_conjTranspose,vec_norm] at h
  have hh (t) : ((GrowthSpreadNext.vec D)ᴴ * factors A B C) () t =
      (Real.sqrt (weights A B C t) : 𝕜) * (Dᴴ * unitFactor (A t)).trace := by
    simp only [Matrix.trace,diag_apply, Matrix.mul_apply,Fintype.sum_prod_type,GrowthSpreadNext.vec,
      factors, GrowthFrame.X,of_apply,conjTranspose_apply,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [GrowthAlignment.rowSquare,Fintype.sum_unique] at h
  simp only [hh,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,
    Real.sq_sqrt (weights_nonneg _ _ _ _)] at h
  exact h.trans (mul_le_of_le_one_right hk (pow_le_one₀ (norm_nonneg _) hn))

theorem clip (J : Finset τ) {k α : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ α) (hg : γ ≤ k*α) :
    ∃ P : U, Proj P ∧ n^2-α-J.card ≤ RCLike.re P.trace ∧
      (∀ t ∈ J, applyP P (A t) = 0) ∧ Bounded A B C P k := by
  let X := factors A B C
  have he : RCLike.re (X*Xᴴ).trace = γ := by
    rw [trace_mul_comm,Matrix.trace]
    simp only [X,diag_apply,gram_diagonal,map_sum,RCLike.ofReal_re,weights]
  obtain ⟨Q,hq,hi,htr,hp⟩ := GrowthSpectral.cutoff
    (Matrix.posSemidef_self_mul_conjTranspose X) k α hk ha (he.le.trans hg)
  obtain ⟨P,hP,hiP,heP,hJ,htrP⟩ := remove Q hi (primal A J)
  refine ⟨P,⟨hP,hiP⟩,?_,?_,clip_bound A B C P Q hq heP hP hk ?_⟩
  · rw [trace_sub,trace_one,map_sub,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul] at htr
    rw [Fintype.card_coe] at htrP
    linarith
  · intro t ht
    ext i j
    exact congrArg (fun D => D (i,j) ⟨t,ht⟩) hJ
  · unfold GrowthLow.Cap
    rw [conjTranspose_mul,hq,← Matrix.mul_assoc,Matrix.mul_assoc Q]
    exact hp

#print axioms clip
end
end GrowthFront
