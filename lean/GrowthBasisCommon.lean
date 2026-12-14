import GrowthBasisCover

/-! A common submeasure under the label laws in all bases forces
a rank-growth tradeoff. It suffices to check a finite family of
bases, one pair per output coefficient. -/
namespace GrowthBasis
open Matrix GrowthExact GrowthConditional GrowthRecord Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ
local notation "U" => unitaryGroup ι ℂ
local notation "N" => (Fintype.card ι : ℝ)^3
local notation "R" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "G" => (∑ t, g t)

def Shared (p : τ → ℝ) :=
  ∀ V W : U, ∃ q, AtBasis A B C V W q ∧ ∀ t, p t ≤ mass q t

theorem submass (p : τ → ℝ) (hp : Shared A B C p) :
    (N * ∑ t, p t)^3 ≤ G^2 * R := by
  choose V W hw using fun t => svd (C t)
  choose q hq hle using fun j => hp (V j) (W j)
  have hh := (grouped A B C V W q hq id hw).2
  refine le_trans ?_ hh
  rw [Finset.mul_sum]
  exact (Odd.strictMono_pow (n:=3) (by decide)).monotone
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hle t t) (by positivity))

theorem common (p : τ → ℝ) (hp : Shared A B C p) (ht : ∑ t, p t = 1) :
    (Fintype.card ι : ℝ)^9 ≤ G^2 * R := by
  have hh := submass A B C p hp
  rw [ht,mul_one,← pow_mul] at hh
  exact hh

theorem finite_tests :
    ∃ V W : τ → unitaryGroup ι ℂ,
      ∀ q : τ → τ × ι × ι → ℝ, (∀ t, AtBasis A B C (V t) (W t) (q t)) →
        (N * ∑ t, mass (q t) t)^3 ≤ G^2 * R := by
  choose V W hw using fun t => svd (C t)
  refine ⟨V,W,fun q hq => ?_⟩
  rw [Finset.mul_sum]
  exact (grouped A B C V W q hq id hw).2

theorem exact_penalty (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    (G - R * (G - N))^3 ≤ G^2 * R :=
  all_bases A B C (exact_tests A B C hid hn)

#print axioms submass
#print axioms common
#print axioms finite_tests
#print axioms exact_penalty
end
end GrowthBasis
