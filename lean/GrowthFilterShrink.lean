import GrowthFilterCover

/-! A two-level filter in any orthonormal basis. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (X : Matrix (ι × ι) (ι × ι) ℂ) (hX : Orth X) (J : Finset (ι × ι)) (s : ℝ)

def offset : ℝ := s * J.card / n^2

def stretch (i : I) := offset J s - if i ∈ J then s else 0

def shrink : U := diagonal (fun i => (exp (stretch J s i) : ℂ)) * X

include hX in
theorem volume (hn : 0 < n) : ‖(shrink X J s).det‖ = 1 := by
  have hd : ‖X.det‖ = 1 := by
    have hh := congrArg (fun Q => ‖Matrix.det Q‖) hX.1
    simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at hh
    nlinarith [norm_nonneg X.det]
  have hz : ∑ i, stretch J s i = 0 := by
    simp only [stretch,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,
      Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,offset]
    field_simp
    ring
  simp only [shrink,det_mul,norm_mul,hd,mul_one,det_diagonal,norm_prod,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _),← Real.exp_sum,hz,Real.exp_zero]

def outside (v : I → ℂ) : ℝ := ∑ i ∈ Jᶜ, ‖(X *ᵥ v) i‖^2

theorem response (v : I → ℂ) :
    ‖shrink X J s * column v‖^2 = exp (offset J s)^2 *
      (exp (-s)^2 * (∑ i, ‖(X *ᵥ v) i‖^2) + (1 - exp (-s)^2) * outside X J v) := by
  rw [col_norm,sq_sqrt (by positivity)]
  let f (i : I) := ‖(X *ᵥ v) i‖^2
  have he (i : I) : ‖(shrink X J s *ᵥ v) i‖^2 =
      exp (offset J s)^2 * (exp (-s)^2 * f i +
        (1 - exp (-s)^2) * (if i ∈ Jᶜ then f i else 0)) := by
    simp only [shrink,← mulVec_mulVec,mulVec_diagonal,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),stretch,sub_eq_add_neg,Real.exp_add]
    by_cases h : i ∈ J <;> simp [h,f] <;> ring
  simp only [he,← mul_sum,sum_add_distrib,sum_ite_mem,univ_inter,outside,f]

#print axioms volume
#print axioms response

end
end GrowthFilter
