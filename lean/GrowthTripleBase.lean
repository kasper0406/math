import GrowthJointResolve

/-! Flatten the coefficient lists and record their linear rank functions. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

def flat {𝕜 ι τ : Type} (A : τ → Matrix ι ι 𝕜) (t : τ) (p : ι × ι) : 𝕜 := A t p.1 p.2

theorem rank {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ]
    (u : τ → κ → ℂ) : GrowthJoint.Three.Rank (dim u) where
  empty := GrowthSigned.empty u
  mono _ _ h := Nat.cast_le.mpr
    (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))))
  submod := submod u

#print axioms rank
end
end GrowthTriple
