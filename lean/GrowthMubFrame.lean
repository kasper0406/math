import GrowthMubDesign
import GrowthMubGauss

/-! A collection of n² quadratic-phase vectors in every odd finite field. -/
namespace GrowthMub
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive)

variable (h : (2:K) ≠ 0)

include hχ h in
theorem frame : Frame (chirp χ) where
  unit := unit χ
  coherence := coherence χ hχ h
  total := total χ hχ
  collision := collision χ hχ h
  ortho := ortho χ hχ
  basis := basis χ hχ

theorem exists_frame (K : Type*) [Field K] [Fintype K] [DecidableEq K] (h : (2:K) ≠ 0) :
    ∃ v : K × K → K → ℂ, Frame v := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hp : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  exact ⟨chirp ψ,frame ψ hp h⟩

#print axioms frame
#print axioms exists_frame
end
end GrowthMub
