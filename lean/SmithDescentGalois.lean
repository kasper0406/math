import SmithDescent
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-! Galois descent for the uniform support test and the product implication.
In particular, algebraically closed ground fields suffice for the
perfect-field product theorem. -/
namespace SmithMixed.Flag
open Price
noncomputable section

variable {L K E I : Type} [Fintype L] {A : L → Type} [∀ l, Fintype (A l)]
    [∀ l, DecidableEq (A l)] [Field K] [Fintype E]
    {t : I → Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

section Galois
variable {F : Type} [Field F] [Algebra K F] [IsGalois K F]

theorem galois_iff (hu : ∀ l i j, (p l).w i = (p l).w j) :
    Passive t (fun j e => algebraMap K F (c j e)) p ↔ Passive t c p := by
  apply Optimal.fixed_iff _ hu
  intro x hx
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => hx σ.toAlgHom

theorem galois_descent (h : UniformProduct F L) : UniformProduct K L := by
  intro I J E D _ _ _ _ A B _ _ _ _ t s c d p r hp hr ht hs
  have hc := (galois_iff (F := F) hp).mpr ht
  have hd := (galois_iff (F := F) hr).mpr hs
  apply Optimal.unmap (algebraMap K F)
  simpa only [map_mul] using h I J E D A B t s _ _ p r hp hr hc hd

end Galois

variable [PerfectField K]

theorem closure_iff (hu : ∀ l i j, (p l).w i = (p l).w j) :
    Passive t (fun j e => algebraMap K (AlgebraicClosure K) (c j e)) p ↔ Passive t c p := by
  let : IsGalois K (AlgebraicClosure K) := ⟨⟩
  exact galois_iff hu

theorem perfect_descent (h : UniformProduct (AlgebraicClosure K) L) : UniformProduct K L := by
  let : IsGalois K (AlgebraicClosure K) := ⟨⟩
  exact galois_descent h

#print axioms galois_iff
#print axioms galois_descent
#print axioms closure_iff
#print axioms perfect_descent
end
end SmithMixed.Flag
