import GrowthSpreadNextFrame

/-! Rank and count lower bounds on the labels that pass all the joint
tests for the projected tensor. -/
namespace GrowthSpreadNext
open Matrix GrowthTurn GrowthExact GrowthDual GrowthRepair Finset Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

open LinearMap in
theorem trace_rank {I : Type} [Fintype I] [DecidableEq I] (K : Matrix I I 𝕜)
    {t : ℝ} (ht : 0 ≤ t) (hk : t ≤ RCLike.re K.trace) :
    t^2 ≤ K.rank * ‖K‖^2 := by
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
  have hw := GrowthCut.trace_bound H K
  rw [hu] at hw
  rw [← hn,← mul_pow]
  exact pow_le_pow_left₀ ht (hk.trans hw) 2

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (A B C : τ → Matrix ι ι 𝕜) (P : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "n" => (Fintype.card ι : ℝ)
local notation "R" => (Fintype.card τ : ℝ)
local notation "γ" => (∑ t, weights A B C t)
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜

/-- The selected contribution has large trace and small squared
Frobenius norm. Neither near-optimality nor a per-product cap is needed. -/
theorem spread (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n)
    {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 1024*b*γ^2*R ≤ n^9) (he : d*R+c*γ ≤ n^3/8) :
    ∃ P : U, Pᴴ=P ∧ P*P=P ∧ 3*n^2/4 ≤ RCLike.re P.trace ∧
      let J := witnesses A B C P b c d
      let Z := part A B C P J
      n^3/2 ≤ RCLike.re Z.trace ∧ n^2*‖Z‖^2 ≤ 4*γ^2 ∧ n^8 ≤ 16*γ^2*Z.rank := by
  obtain ⟨Q,hq,hi,htr,hk⟩ := choose_projector A B C hn
  refine ⟨Q,hq,hi,htr,?_⟩
  intro J Z
  have ht : n^3/2 ≤ RCLike.re Z.trace := by
    unfold Z
    rw [part_trace]
    exact witness_trace A B C Q hid hq hi htr hb hc hd hs he
  have hg : 0 ≤ γ := sum_nonneg fun t _ => weights_nonneg _ _ _ _
  have hu : ‖Z‖^2 ≤ 4*γ/n^2*γ := part_bound A B C Q (by positivity) hk J
  have hw : n^2*‖Z‖^2 ≤ 4*γ^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ n^2)) (le_of_eq ?_)
    field_simp
  refine ⟨ht,hw,?_⟩
  have hr := trace_rank Z (by positivity) ht
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg n),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) Z.rank)]

omit [Fintype τ] [DecidableEq τ] [DecidableEq ι] in
theorem rank_bounds (J : Finset τ) :
    (part A B C P J).rank ≤ (primal A J).rank ∧
    (part A B C P J).rank ≤ (dual B C J).rank ∧
    (part A B C P J).rank ≤ J.card := by
  have hh : (part A B C P J).rank ≤ (primal A J).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right P _)
  exact ⟨hh,Matrix.rank_mul_le_right _ _, hh.trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe J))⟩

#print axioms spread
#print axioms rank_bounds
end
end GrowthSpreadNext
