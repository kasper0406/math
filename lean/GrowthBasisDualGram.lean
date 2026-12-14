import GrowthBasisDual

/-! Quadratic bound on a sum of dictionary atoms. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

variable {D : τ → Matrix ι ι ℂ} {μ m : ℝ} (h : Frame D μ m)

include h in
theorem gram (x : τ → ℂ) :
    ‖∑ t, x t • D t‖^2 ≤ ∑ t, ‖x t‖^2 + μ * (∑ t, ‖x t‖)^2 := by
  classical
  let W := ∑ t, x t • D t
  have he : ‖W‖^2 = ‖(Wᴴ * W).trace‖ := by
    rw [trace_mul_comm,square_trace,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]
  let f (t s : τ) := ((x t • D t)ᴴ * (x s • D s)).trace
  have hf (t s : τ) :
      ‖f t s‖ ≤ (if t=s then ‖x t‖^2 else 0) + μ * ‖x t‖ * ‖x s‖ := by
    unfold f
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,norm_mul,norm_star,norm_mul]
    by_cases hts : t=s
    · subst s
      rw [ite_eq_left rfl]
      have hp := (trace_bound (D t) (D t)).trans
        ((mul_le_mul (h.unit t) (h.unit t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg (x t)) (norm_nonneg (x t)))
      linarith only [hh,mul_nonneg h.nonneg (sq_nonneg ‖x t‖)]
    rw [ite_eq_right hts,zero_add]
    linarith only [mul_le_mul_of_nonneg_left (h.pair t s hts)
      (mul_nonneg (norm_nonneg (x t)) (norm_nonneg (x s)))]
  have he' : (Wᴴ * W).trace = ∑ t, ∑ s, f t s := by
    simp only [W,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,trace_sum,f]
    exact sum_comm
  change ‖W‖^2 ≤ _
  rw [he,he']
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun t _ => (norm_sum_le _ _).trans
    (sum_le_sum fun s _ => hf t s))).trans_eq ?_
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_ite_eq,mem_univ,ite_true]
  ring

def weight (z : ℂ) : ℂ := (‖z‖ : ℂ) * z

theorem weight_norm (z : ℂ) : ‖weight z‖ = ‖z‖^2 := by
  rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq]

theorem weight_pair (z : ℂ) : star (weight z) * z = ((‖z‖^3:ℝ):ℂ) := by
  rw [weight,star_mul',mul_assoc,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_mul']
  push_cast
  ring

#print axioms gram
#print axioms weight_norm
#print axioms weight_pair
end
end GrowthBasis.Dual
