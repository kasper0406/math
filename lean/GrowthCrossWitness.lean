import GrowthCrossSigned

/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

/-- A signed threshold forces every individual correlation to exceed it. -/
theorem gain {X Y Z D E F : M} {u : ℝ} (hu : 0 ≤ u)
    (h : u*growth D E F*(corr X D^2+corr Y E^2+corr Z F^2) < |hit X Y Z D E F|) :
    u < corr X D ∧ u < corr Y E ∧ u < corr Z F := by
  let a := corr X D
  let b := corr Y E
  let e := corr Z F
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have he : 0 ≤ e := norm_nonneg _
  have hg : 0 ≤ growth D E F := by unfold growth; positivity
  have hh : u*(a^2+b^2+e^2) < a*b*e := by
    apply lt_of_mul_lt_mul_left _ hg
    rw [← mul_assoc,mul_comm (growth D E F) u]
    exact h.trans_le (hit_abs _ _ _ _ _ _)
  have he₁ : b*e ≤ a^2+b^2+e^2 := by nlinarith [sq_nonneg (b-e)]
  have he₂ : a*e ≤ a^2+b^2+e^2 := by nlinarith [sq_nonneg (a-e)]
  have he₃ : a*b ≤ a^2+b^2+e^2 := by nlinarith [sq_nonneg (a-b)]
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc a] at hh
    exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left he₁ hu).trans_lt hh) (by positivity)
  · rw [mul_comm a,mul_assoc b] at hh
    exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left he₂ hu).trans_lt hh) (by positivity)
  · rw [mul_comm _ e] at hh
    exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left he₃ hu).trans_lt hh) (by positivity)

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

def response (X Y Z : M) (u : ℝ) (s : τ) :=
  u*g s * (corr X (A s)^2 + corr Y (B s)^2 + corr Z (C s)^2)

/-- The three simultaneous tests use the same clipped covariance caps. -/
theorem response_le {k u : ℝ} (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (X Y Z : M) (hx : applyP P X = X) (hy : applyP Q Y = Y) (hz : applyP R Z = Z)
    (hx' : ‖X‖ ≤ 1) (hy' : ‖Y‖ ≤ 1) (hz' : ‖Z‖ ≤ 1) :
    ∑ s, response A B C X Y Z u s ≤ 3*u*k := by
  have ha := hA X hx hx'
  have hb : ∑ s, g s * (corr Y (B s))^2 ≤ k := by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hB Y hy hy'
  have hc : ∑ s, g s * (corr Z (C s))^2 ≤ k := by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hC Z hz hz'
  simp only [response,mul_assoc,mul_add,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_left hc hu]

omit [Fintype τ] in
theorem response_nn (X Y Z : M) {u : ℝ} (hu : 0 ≤ u) (s : τ) :
    0 ≤ response A B C X Y Z u s := by unfold response growth; positivity

end
end GrowthCross
