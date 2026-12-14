import GrowthFusionLaw

/-! A capped law for a complex identity resolution. The products use
ordinary transpose throughout. -/
namespace GrowthSlice
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "V" => Matrix ι Unit ℂ
local notation "U" => Matrix ι ι ℂ
variable (x y : τ → Matrix ι Unit ℂ) (L M X Y : Matrix ι ι ℂ)
  (hX : Orth X) (hY : Orth Y)
  (hid : ∑ t, x t * (y t)ᵀ = 1)
local notation "g" => (fun t => ‖x t‖ * ‖y t‖)

def constant : ℝ := 4 * exp 6

theorem constant_pos : 0 < constant := by unfold constant; positivity

def cost (t : τ) : ℝ := ‖L*x t‖*‖M*y t‖

def Law (p : τ → ℝ) : Prop :=
  (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t ∧ n * p t ≤ g t) ∧
    ∀ L M : U, ‖L.det‖ = 1 → ‖M.det‖ = 1 →
      (∀ t, 0 < p t → 0 < cost x y L M t) ∧
      log (n/constant) ≤ GrowthFraction.entropy p + ∑ t, p t * log (cost x y L M t)

end
end GrowthSlice
