import GrowthExact

/-! Marginal tests required of a collection of n² unit vectors. -/
namespace GrowthMub
open Finset
noncomputable section

def transition {K : Type*} [Fintype K] (v w : K → ℂ) : ℝ :=
  ‖∑ x, star (v x) * w x‖ ^ 2

structure Frame {K : Type*} [Fintype K] (v : K × K → K → ℂ) : Prop where
  unit : ∀ t, ∑ x, ‖v t x‖^2 = (1:ℝ)
  coherence : ∀ i j, i ≠ j → transition (v i) (v j) ≤ 1/(Fintype.card K:ℝ)
  total : ∀ u : K → ℂ, (∑ x, ‖u x‖^2) = 1 → (∑ t, transition u (v t)) = (Fintype.card K:ℝ)
  collision : ∀ u : K → ℂ, (∑ x, ‖u x‖^2) = 1 → (∑ t, transition u (v t)^2) ≤ 2
  ortho : ∀ a i j, i ≠ j → transition (v (a,i)) (v (a,j)) = 0
  basis : ∀ a (u : K → ℂ), (∑ x, ‖u x‖^2) = 1 → (∑ b, transition u (v (a,b))) = (1:ℝ)

end
end GrowthMub
