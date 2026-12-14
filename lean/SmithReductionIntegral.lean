import SmithReductionBasis
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Algebraic.Integral

/-! A common denominator controls every coefficient of a finite table. -/
namespace SmithGauge.Reduction
open Finset Matrix IsLocalRing
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]
variable {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
variable (v : Valuation L ℝ≥0) (ψ : K →+* L)
    (ρ : R →+* v.valuationSubring) (hρ : ∀ a, (ρ a : L) = ψ (algebraMap R K a))

omit [IsDomain R] in
include hρ in
theorem integral_le (x : K) (hx : IsIntegral R x) : v (ψ x) ≤ 1 := by
  obtain ⟨p,hp,he⟩ := hx
  apply (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
  refine ⟨p.map ρ,hp.map _,?_⟩
  have hc : (algebraMap v.valuationSubring L).comp ρ = ψ.comp (algebraMap R K) :=
    RingHom.ext hρ
  rw [Polynomial.eval₂_map,hc,← Polynomial.hom_eval₂,he,map_zero]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]

theorem denominator (R : Type) [CommRing R] [IsDomain R] [Algebra R K]
    [Algebra.IsAlgebraic R K] (T : Tables K owner r Q) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (ψ : K →+* L)
      (ρ : R →+* v.valuationSubring), (∀ a, (ρ a : L) = ψ (algebraMap R K a)) →
      residue _ (ρ d) ≠ 0 → ∀ i j, v (ψ (T i j)) ≤ 1 := by
  classical
  let f : Addresses owner r Q → K := fun u => T u.1 u.2
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (univ.image f)
  refine ⟨d,hd,?_⟩
  intro L hL v ψ ρ hρ he i j
  have hu := (SmithReduction.residue_ne_zero_iff v (ρ d)).mp he
  rw [hρ] at hu
  have hj : IsIntegral R (d • T i j) :=
    h _ (mem_image.mpr ⟨⟨i,j⟩,mem_univ _,rfl⟩)
  have hc := integral_le v ψ ρ hρ _ hj
  rwa [Algebra.smul_def,map_mul,map_mul,hu,one_mul] at hc

#print axioms denominator

end
end SmithGauge.Reduction
