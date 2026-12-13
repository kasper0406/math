import GrowthExact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A rank budget for the orthogonal projection onto a sum of ranges. -/
namespace GrowthSpan
open Matrix Module Finset LinearMap
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem projection_norm_sq (H : Matrix ι ι 𝕜) (ha : Hᴴ = H) (hp : H * H = H) :
    ‖H‖ ^ 2 = RCLike.re H.trace := by
  have he := congrArg RCLike.re (GrowthExact.square_trace H)
  rw [ha, hp, RCLike.ofReal_re] at he
  exact he.symm

/-- Trace-one idempotents have a common orthogonal range projection
whose trace is at most their number. The idempotents need not be Hermitian. -/
theorem projection (P : τ → Matrix ι ι 𝕜) (hproj : ∀ t, P t * P t = P t)
    (ht : ∀ t, (P t).trace = 1) :
    ∃ H : Matrix ι ι 𝕜, Hᴴ = H ∧ H * H = H ∧ (∀ t, H * P t = P t) ∧
      RCLike.re H.trace ≤ Fintype.card τ := by
  classical
  let b := (EuclideanSpace.basisFun ι 𝕜).toBasis
  let S := fun t => LinearMap.range (Matrix.toLin b b (P t))
  have hone (t : τ) : finrank 𝕜 (S t) = 1 := by
    have hh : IsIdempotentElem (Matrix.toLin b b (P t)) := by
      change ((Matrix.toLin b b (P t)) ∘ₗ (Matrix.toLin b b (P t))) = _
      rw [← Matrix.toLin_mul b b b, hproj]
    have he := hh.isProj_range.trace
    rw [Matrix.trace_toLin_eq, ht] at he
    unfold S
    exact_mod_cast he.symm
  have hdim (s : Finset τ) : finrank 𝕜 ↥(s.sup S) ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sup_insert, card_insert_of_notMem ha]
      apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      rw [hone, add_comm]
      exact Nat.add_le_add_right ih _
  let U := univ.sup S
  let F := U.starProjection.toLinearMap
  let H := LinearMap.toMatrix b b F
  have he : Matrix.toLin b b H = F := Matrix.toLin_toMatrix _ _ _
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [H, b, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, RCLike.star_def, inner_conj_symm]
    exact U.starProjection_isSymmetric _ _
  · apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b, he]
    exact U.isSymmetricProjection_starProjection.1
  · intro t
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b, he]
    apply LinearMap.ext
    intro x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact (Finset.le_sup (f := S) (mem_univ t)) (show (Matrix.toLin b b (P t)) x ∈ S t from
      LinearMap.mem_range_self _ x)
  · have htr := U.isSymmetricProjection_starProjection.1.isProj_range.trace
    rw [Submodule.range_starProjection] at htr
    rw [← Matrix.trace_toLin_eq _ b, he, htr, RCLike.natCast_re]
    exact Nat.cast_le.mpr (by simpa only [card_univ] using hdim univ)

#print axioms projection_norm_sq
#print axioms projection
end
end GrowthSpan
