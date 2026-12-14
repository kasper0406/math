import GrowthMoment

namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

def factors := GrowthFrame.X (weights A B C) (fun t => unitFactor (A t))

theorem moment_entry (x y : ι × ι) :
    (factors A B C * (factors A B C)ᴴ) x y =
      column A B C y.1 y.2 x.1 x.2 := by
  rw [Matrix.mul_apply,column,Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [factors,GrowthFrame.X,Matrix.of_apply,conjTranspose_apply,star_mul,
    Matrix.smul_apply,smul_eq_mul,RCLike.star_def,RCLike.conj_ofReal]
  have h : (Real.sqrt (weights A B C t) : 𝕜)^2 = weights A B C t :=
    by rw [← RCLike.ofReal_pow, Real.sq_sqrt (weights_nonneg _ _ _ _)]
  linear_combination unitFactor (A t) x.1 x.2 *
    starRingEnd 𝕜 (unitFactor (A t) y.1 y.2) * h

omit [Fintype τ] in
theorem gram_diagonal (t : τ) :
    ((factors A B C)ᴴ * factors A B C) t t = (weights A B C t : 𝕜) := by
  rw [Matrix.mul_apply]
  have he (x : ι × ι) :
      ((factors A B C)ᴴ) t x * factors A B C x t =
      ((weights A B C t * ‖unitFactor (A t) x.1 x.2‖^2 : ℝ) : 𝕜) := by
    simp only [factors,GrowthFrame.X,conjTranspose_apply,Matrix.of_apply,
      RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,norm_mul,mul_pow,
      RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (weights_nonneg A B C t)]
  simp_rw [he]
  rw [← RCLike.ofReal_sum,← mul_sum,Fintype.sum_prod_type,← GrowthAlignment.rowSquare (unitFactor (A t))]
  by_cases ha : A t = 0
  · simp [weights,growth,ha]
  · rw [unit_norm _ ha,one_pow,mul_one]

private theorem trace_rotate {I : Type} [Fintype I] (X : Matrix I τ 𝕜) :
    ‖Xᴴ*X‖^2 = ‖X*Xᴴ‖^2 := by
  apply RCLike.ofReal_injective (K:=𝕜)
  rw [← GrowthFrame.rect_trace,← GrowthFrame.rect_trace,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
    trace_mul_comm Xᴴ,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

def energyCap (b ε : ℝ) :=
  ((∑ t, weights A B C t) + n^3) * (n + 2*n*b + 2*ε)

theorem frame_cap (h : Efficient b ε A B C) :
    ‖(factors A B C)ᴴ * factors A B C‖^2 ≤ energyCap A B C b ε := by
  rw [trace_rotate,GrowthAlignment.rowSquare,sum_comm]
  refine Eq.trans_le ?_ (column_total A B C h)
  refine sum_congr rfl fun y _ => ?_
  simp only [moment_entry,Fintype.sum_prod_type,GrowthAlignment.rowSquare]

theorem weight_energy (h : Efficient b ε A B C) :
    ∑ t, (weights A B C t)^2 ≤ energyCap A B C b ε := by
  refine le_trans ?_ (frame_cap A B C h)
  rw [GrowthAlignment.rowSquare]
  refine sum_le_sum fun t _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun i => ‖((factors A B C)ᴴ * factors A B C) t i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ t))
  rw [gram_diagonal,RCLike.norm_ofReal,abs_of_nonneg (weights_nonneg _ _ _ _)]

end
end GrowthRepair
