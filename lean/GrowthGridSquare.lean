import GrowthGridHermite

/-! Reflection across the circle of radius 1/16 preserves the sum
of weighted squared coefficients. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate

def sqMass (n : ℕ) (p : K[X]) := ∑ j ∈ range n, (‖p.coeff j‖ * (1/16:ℝ)^j)^2

def line (a b : K) := C a * X + C b

theorem swap (a b x y : K) :
    ‖a*x + b*y‖^2 - ‖(16*conj b)*x + (conj a/16)*y‖^2 =
    (‖a‖^2-256*‖b‖^2) * (‖x‖^2-(1/16:ℝ)^2*‖y‖^2) := by
  simp only [div_eq_mul_inv,← RCLike.ofReal_ofNat (K:=K) 16,
    ← RCLike.ofReal_inv,RCLike.norm_sq_eq_def,map_add,RCLike.mul_re,
    RCLike.mul_im,RCLike.conj_re,RCLike.conj_im,RCLike.ofReal_re,RCLike.ofReal_im]
  ring

theorem line_zero (a b : K) (p : K[X]) : (line a b * p).coeff 0 = b * p.coeff 0 := by
  rw [line,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,
    zero_add,coeff_C_mul]

theorem line_succ (a b : K) (p : K[X]) (n : ℕ) :
    (line a b * p).coeff (n+1) = a * p.coeff n + b * p.coeff (n+1) := by
  rw [line,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul]

theorem reflection (a b : K) (p : K[X]) (n : ℕ) :
    sqMass (n+1) (line a b * p) - sqMass (n+1) (line (16*conj b) (conj a/16) * p) =
      -(‖a‖^2-256*‖b‖^2) * ((1/16:ℝ)^(n+1))^2 * ‖p.coeff n‖^2 := by
  induction n with
  | zero =>
    simp only [sqMass,range_one,sum_singleton,line_zero,pow_zero,mul_one,norm_mul,
      norm_div,RCLike.norm_conj,zero_add,pow_one,RCLike.norm_ofNat]
    ring
  | succ n ih =>
    unfold sqMass at ih ⊢
    rw [sum_range_succ,sum_range_succ _ (n+1),line_succ,line_succ]
    linear_combination ih + ((1/16:ℝ)^(n+1))^2 * swap a b (p.coeff n) (p.coeff (n+1))

#print axioms reflection
end
end GrowthGrid
