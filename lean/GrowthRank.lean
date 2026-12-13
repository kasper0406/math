import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.RCLike.Basic

/-! Counting a resolution of the identity with trace-one idempotent ranges. -/
namespace GrowthRank
open Module LinearMap Matrix
variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- Each term lands in the one-dimensional range of its projection. Together
the terms define an injection into the product of those ranges. -/
theorem count (P M : τ → Matrix ι ι 𝕜) (hid : ∑ t, M t = 1)
    (hfix : ∀ t, P t * M t = M t) (hproj : ∀ t, P t * P t = P t)
    (ht : ∀ t, (P t).trace = 1) : Fintype.card ι ≤ Fintype.card τ := by
  let S := fun t => LinearMap.range (P t).toLin'
  have hone (t : τ) : finrank 𝕜 (S t) = 1 := by
    have hh : IsIdempotentElem (P t).toLin' := by
      change ((P t).toLin' ∘ₗ (P t).toLin') = _
      rw [← Matrix.toLin'_mul,hproj]
    have he := hh.isProj_range.trace
    rw [Matrix.trace_toLin'_eq,ht] at he
    unfold S
    exact_mod_cast he.symm
  have hmem (t : τ) (x : ι → 𝕜) : (M t).toLin' x ∈ S t := by
    refine ⟨(M t).toLin' x,?_⟩
    rw [← LinearMap.comp_apply,← Matrix.toLin'_mul,hfix]
  let F : (ι → 𝕜) →ₗ[𝕜] ((t : τ) → S t) :=
    LinearMap.pi fun t => (M t).toLin'.codRestrict (S t) (hmem t)
  have hi : Function.Injective F := by
    intro x y he
    have hm (t : τ) : (M t).toLin' x = (M t).toLin' y :=
      congrArg Subtype.val (congrFun he t)
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hm t)
    rw [← LinearMap.sum_apply,← LinearMap.sum_apply,← map_sum, hid] at h
    simpa using h
  have hinj := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at hinj
  simpa only [hone,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using hinj

#print axioms count
end GrowthRank
