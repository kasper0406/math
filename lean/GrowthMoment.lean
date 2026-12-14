import GrowthShift

namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

/-- The (i,j) column of the weighted frame operator, reshaped as a matrix. -/
def column (i j : ι) : M :=
  ∑ t, ((weights A B C t : 𝕜) * star (unitFactor (A t) i j)) • unitFactor (A t)

def diagonalMass (i j : ι) : ℝ :=
  ∑ t, weights A B C t * ‖unitFactor (A t) i j‖^2

theorem shift_quadratic (h : Efficient b ε A B C) (i j : ι) (D : M) :
    2 * RCLike.re (D * (column A B C i j)ᴴ).trace ≤
      (diagonalMass A B C i j + n) * ‖D‖^2 + (n + 2*n*b + 2*ε) := by
  have hc : RCLike.re (D * (column A B C i j)ᴴ).trace =
      ∑ t, weights A B C t *
        RCLike.re (((unitFactor (A t) i j) • D)*(unitFactor (A t))ᴴ).trace := by
    simp only [column,conjTranspose_sum,conjTranspose_smul,Matrix.mul_sum,
      Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,star_mul,
      RCLike.star_def,RCLike.conj_ofReal,Matrix.smul_mul,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_comm _ (weights A B C t : 𝕜),mul_assoc,RCLike.re_ofReal_mul]
    simp
  have hs := sum_le_sum (s:=univ) (fun t _ => shift_save (A t) (B t) (C t) D i j)
  have hp := shift_price A B C h i j D
  have he := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) (sq_nonneg (‖D‖-1))
  rw [hc,add_mul,diagonalMass]
  simp only [mul_sub,sum_sub_distrib,mul_assoc,← mul_sum,weights] at hs hp ⊢
  simp only [mul_left_comm _ (2:ℝ),← mul_sum] at hs
  simp only [← mul_assoc,← sum_mul] at hs
  linarith only [hs,hp,he]

private theorem max_quadratic (U : M) (d k : ℝ) (hd : 0 < d)
    (h : ∀ D : M, 2 * RCLike.re (D * Uᴴ).trace ≤ d * ‖D‖^2 + k) :
    ‖U‖^2 ≤ d*k := by
  have he := h ((d : 𝕜)⁻¹ • U)
  rw [Matrix.smul_mul,trace_smul,square_trace,smul_eq_mul,← RCLike.ofReal_inv,
    ← RCLike.ofReal_mul,RCLike.ofReal_re,norm_smul,RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hd)] at he
  field_simp at he
  linarith only [he]

theorem column_bound (h : Efficient b ε A B C) (i j : ι) :
    ‖column A B C i j‖^2 ≤
      (diagonalMass A B C i j + n) * (n + 2*n*b + 2*ε) := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hd : 0 ≤ diagonalMass A B C i j :=
    sum_nonneg fun t _ => mul_nonneg (weights_nonneg _ _ _ t) (sq_nonneg _)
  exact max_quadratic _ _ _ (by positivity) (shift_quadratic A B C h i j)

theorem mass_total :
    ∑ x : ι × ι, diagonalMass A B C x.1 x.2 = ∑ t, weights A B C t := by
  unfold diagonalMass
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum,Fintype.sum_prod_type,← GrowthAlignment.rowSquare (unitFactor (A t))]
  by_cases ha : A t = 0
  · simp [weights,growth,ha]
  · rw [unit_norm _ ha,one_pow,mul_one]

theorem column_total (h : Efficient b ε A B C) :
    (∑ x : ι × ι, ‖column A B C x.1 x.2‖^2) ≤
      ((∑ t, weights A B C t) + n^3) * (n + 2*n*b + 2*ε) := by
  refine (sum_le_sum (s:=univ) (fun (x : ι × ι) _ => column_bound A B C h x.1 x.2)).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,mass_total,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul]
  ring

end
end GrowthRepair
