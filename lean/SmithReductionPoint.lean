import SmithSupportField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Any faithful coefficient ring, even one with zero divisors, admits
a field-valued point above the generic point of the base. -/
namespace SmithGauge.Reduction
open Finset
open scoped nonZeroDivisors
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]

omit [IsAlgClosed K] in
theorem point {A : Type} [CommRing A] (f : R →+* A) (hf : Function.Injective f) :
    ∃ (L : Type) (_ : Field L) (g : A →+* L) (j : K →+* L),
      ∀ a, g (f a) = j (algebraMap R K a) := by
  let S := (nonZeroDivisors R).map f
  have hd : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hy)
      (hf ((Ideal.mem_bot.mp hx).trans (map_zero f).symm))
  obtain ⟨p,hp,_,hdp⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
  let L := AlgebraicClosure (FractionRing (A ⧸ p))
  let θ := (algebraMap (FractionRing (A ⧸ p)) L).comp
    (algebraMap (A ⧸ p) (FractionRing (A ⧸ p)))
  have ht : Function.Injective θ :=
    (algebraMap (FractionRing (A ⧸ p)) L).injective.comp (IsFractionRing.injective _ _)
  let g := θ.comp (Ideal.Quotient.mk p)
  let α : Algebra R L := (g.comp f).toAlgebra
  have hi : Function.Injective (algebraMap R L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have hu : Ideal.Quotient.mk p (f x) = 0 := ht (hx.trans (map_zero θ).symm)
    exact Set.disjoint_left.mp hdp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
      ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let j : K →ₐ[R] L := IsAlgClosed.lift
  exact ⟨L,inferInstance,g,j.toRingHom,fun a => (j.commutes a).symm⟩

#print axioms point

end
end SmithGauge.Reduction
