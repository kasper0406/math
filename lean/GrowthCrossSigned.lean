import GrowthChainChoice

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

theorem hit_split (X Y Z D A B C : M) :
    hit X Y D A B C =
      hit X Y Z A B C - ‖Z-D‖ * hit X Y (unitFactor (Z-D)) A B C := by
  have he : (‖Z-D‖ : 𝕜) • unitFactor (Z-D) = Z-D := by
    ext i j
    exact GrowthTurn.restore _ i j
  have hr : hit X Y ((‖Z-D‖ : 𝕜) • unitFactor (Z-D)) A B C =
      ‖Z-D‖ * hit X Y (unitFactor (Z-D)) A B C := by
    rw [hit_eq,hit_eq,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
      ← mul_assoc,← mul_assoc,mul_comm _ (star _),mul_assoc,star_mul,star_star,
      mul_comm _ (↑‖Z-D‖ : 𝕜),RCLike.re_ofReal_mul,mul_assoc]
  rw [← hr,he,hit_eq,hit_eq,hit_eq,conjTranspose_sub,Matrix.sub_mul,trace_sub,
    mul_sub,mul_sub,star_sub,map_sub]
  ring

theorem hit_abs (X Y Z A B C : M) :
    |hit X Y Z A B C| ≤ growth A B C * (corr X A * corr Y B * corr Z C) := by
  rw [hit_eq,RCLike.star_def,RCLike.conj_re]
  refine (RCLike.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul,norm_mul,corr_eq,corr_eq,corr_eq,growth]
  ring

omit [DecidableEq ι] in
theorem proj_smul (H : U) (x : 𝕜) (D : M) : applyP H (x • D) = x • applyP H D := by
  ext i j
  simp only [applyP,of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

omit [DecidableEq ι] in
theorem proj_sub (H : U) (D E : M) : applyP H (D-E) = applyP H D - applyP H E := by
  ext i j
  simp only [applyP,of_apply,Matrix.sub_apply,mul_sub,sum_sub_distrib]

/-- Passing from unnormalized distance to distance inside the clipped unit ball. -/
theorem angle (R H : U) (hr : Proj R) (hh : Proj H) (hrh : R*H=H)
    (C : M) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 < ν)
    (hl : c < ‖applyP R (unitFactor C)‖) (ha : dev R H C < c*ν) :
    ‖direction R C - applyP H (direction R C)‖ < ν := by
  have hhR : H*R=H := by simpa only [conjTranspose_mul,hr.1,hh.1] using congrArg conjTranspose hrh
  have hC : ‖C‖ ≠ 0 := by
    intro hz
    have hw := (contract _ hr.1 hr.2 (unitFactor C)).trans_eq
      (show ‖unitFactor C‖ = 0 by simp [unitFactor,hz])
    exact hl.not_ge (hw.trans hc)
  have h₀ : (‖C‖ : 𝕜) • applyP R (unitFactor C) = applyP R C := by
    rw [← proj_smul,show (‖C‖ : 𝕜) • unitFactor C = C by
      ext i j
      exact GrowthTurn.restore _ i j]
  have h₁ := congrArg norm h₀
  rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h₁
  have h₂ : (‖applyP R (unitFactor C)‖ : 𝕜) • direction R C = applyP R (unitFactor C) := by
    have hc' : (‖C‖ : 𝕜) ≠ 0 := by simpa using hC
    apply smul_right_injective _ hc'
    dsimp only
    rw [← mul_smul,← RCLike.ofReal_mul,h₁,h₀]
    ext i j
    exact GrowthTurn.restore _ i j
  apply lt_of_mul_lt_mul_left _ (hc.trans hl.le)
  rw [← abs_of_nonneg (norm_nonneg (applyP R (unitFactor C))),← RCLike.norm_ofReal (K:=𝕜),
    ← norm_smul,smul_sub,h₂,← proj_smul,h₂,compose,hhR,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]
  exact ha.trans_le (mul_le_mul_of_nonneg_right hl.le hν.le)

#print axioms angle
end
end GrowthCross
