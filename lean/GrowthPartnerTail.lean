import GrowthPartnerSlice

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype I]
local notation "C" => Matrix I I 𝕜
local notation "Map" => Matrix J (I × I) 𝕜
variable (X Y Z : Matrix J (I × I) 𝕜) (A B D : τ → Matrix I I 𝕜)

def hit (p : ℝ) (t : τ) (i : J) : Prop :=
  p * ‖B t‖ < ‖readout Y B t i ()‖ ∧ p * ‖D t‖ < ‖readout Z D t i ()‖

open scoped Classical in
def retained (p : τ → ℝ) (t : τ) : V :=
  of fun i _ => if hit Y Z B D (p t) t i then pair Y Z B D t i () else 0

omit [DecidableEq J] in
theorem read_bound (h : Bound 1024 X) (t : τ) : ‖readout X A t‖ ≤ 32*‖A t‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  classical
  have he := h.act (GrowthSpreadNext.vec (A t))
  rw [GrowthSpreadNext.vec_norm] at he
  exact he.trans_eq (by ring)

omit [DecidableEq J] [Fintype J] in
theorem discard (p : τ → ℝ) (t : τ) (i : J) :
    ‖(pair Y Z B D t-retained Y Z B D p t) i ()‖^2 ≤
      (p t*‖B t‖)^2*‖readout Z D t i ()‖^2 + (p t*‖D t‖)^2*‖readout Y B t i ()‖^2 := by
  classical
  by_cases he : hit Y Z B D (p t) t i
  · simp only [Matrix.sub_apply,retained,of_apply,ite_eq_left he,sub_self,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  simp only [Matrix.sub_apply,retained,of_apply,ite_eq_right he,sub_zero,pair,norm_mul,mul_pow]
  unfold hit at he
  rw [not_and_or,not_lt,not_lt] at he
  rcases he with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
      |>.trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
      |>.trans_eq (by ring)

omit [DecidableEq J] in
theorem loss (hy : Bound 1024 Y) (hz : Bound 1024 Z) (p : τ → ℝ)
    (t : τ) (hp : 0 ≤ p t) :
    ‖pair Y Z B D t-retained Y Z B D p t‖ ≤ 64*p t*‖B t‖*‖D t‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hu := sum_le_sum (s:=univ) (fun i _ => discard Y Z B D p t i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  have he (v : V) : ‖v‖^2 = ∑ i, ‖v i ()‖^2 := by
    simp only [rowSquare,Fintype.sum_unique]
  rw [← he,← he,← he] at hu
  apply hu.trans
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (read_bound Z D hz t) 2)
      (sq_nonneg (p t*‖B t‖)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (read_bound Y B hy t) 2)
      (sq_nonneg (p t*‖D t‖)))
  apply hh.trans
  linarith only [sq_nonneg (p t*‖B t‖*‖D t‖)]

#print axioms loss

end
end GrowthPartner
