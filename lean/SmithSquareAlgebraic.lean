import SmithSquareTrivial
import SmithDescentRegular

/-! No single finite stage is required to work simultaneously for all powers. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable [Algebra K L] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hφ : ∀ x, w (algebraMap K L x) = v x)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)

include hφ h hp hi in
theorem finite_regular [FiniteDimensional K L] :
    regularized v owner p F = regularized w owner p (fun x => algebraMap K L (F x)) := by
  obtain ⟨C,hC⟩ := all_fields v w hφ owner p h hp
  exact regularized_eq owner p h hp hφ F i hi C fun n => hC _ _ (Descent.nonzero F i hi n)

include hφ h hp hi in
theorem algebraic [Algebra.IsAlgebraic K L] :
    regularized v owner p F = regularized w owner p (fun x => algebraMap K L (F x)) := by
  refine le_antisymm ?_ (regularized_map_le owner p h hp hφ F i hi)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  dsimp only
  rw [Descent.map_power (algebraMap K L) F,h.stages owner p _ w hp _ (Descent.nonzero F i hi (n+1)),
    le_div_iff₀ (by positivity)]
  obtain ⟨B,_⟩ := finite_moves K (1 : Moves L (fun _ : E => 1))
  let : Nonempty (FiniteStage K L) := ⟨B⟩
  apply le_ciInf
  intro S
  let : FiniteDimensional K S.val := S.property
  let u := w.comap (algebraMap S.val L)
  have he (x : K) : u (algebraMap K S.val x) = v x := hφ x
  have hb := regularized_le owner p u h hp (fun x => algebraMap K S.val (F x)) i
    ((map_ne_zero_iff _ (algebraMap K S.val).injective).mpr hi) (n+1) (by omega)
  rw [← finite_regular v u he owner p h hp F i hi,Descent.map_power (algebraMap K S.val) F,Nat.cast_succ,
    le_div_iff₀ (by positivity)] at hb
  exact hb

#print axioms finite_regular
#print axioms algebraic

end
end SmithGauge.Square
