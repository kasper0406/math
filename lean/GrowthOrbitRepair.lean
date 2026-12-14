import GrowthOrbitProbe
import GrowthBasisDualTriple

/-! A dual bound for correcting a list of products. The correction may
use any number of additional terms. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthBasis.Dual
variable {K T U : Type} [Fintype K] [Fintype T] [Fintype U]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix K K ℂ
local notation "r" => (Fintype.card T:ℝ)
variable {D E H : T → Matrix K K ℂ} {μ b : ℝ}

variable [DecidableEq K]

theorem residual (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    (F : M) (X Y Z : U → L)
    (he : F + ∑ i, term (X i) (Y i) (Z i) = 1) :
    Complex.re ((probe D E H)ᴴ * F).trace ≤
      r + (1+μ*b^2) * ∑ i, growth (X i) (Y i) (Z i) := by
  have hp := elementary hD hE hH
  rw [← he,Matrix.mul_add,Matrix.mul_sum,trace_add,trace_sum,Complex.add_re,Complex.re_sum] at hp
  have hn (i : U) : -((1+μ*b^2) * growth (X i) (Y i) (Z i)) ≤
      Complex.re ((probe D E H)ᴴ * term (X i) (Y i) (Z i)).trace :=
    (neg_le_neg (GrowthBasis.Dual.triple hD hE hH (X i) (Y i) (Z i))).trans
      (abs_le.mp (Complex.abs_re_le_norm _)).1
  have h := sum_le_sum (s:=univ) (fun i _ => hn i)
  rw [sum_neg_distrib,← Finset.mul_sum] at h
  linarith only [h,hp]

omit [DecidableEq K] [Fintype K] in
theorem scaled (w : ℝ) (A B C : L) :
    term ((w:ℂ) • A) B C = (w:ℂ) • term A B C := by
  ext ⟨i,j,k⟩ ⟨l,s,t⟩
  simp only [Matrix.smul_apply,term_apply,smul_eq_mul,mul_assoc]

theorem correction (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    {A B C : T → L} {a : ℝ} (ha : ∀ t, Hit D (A t) t μ a)
    (hb : ∀ t, Hit E (B t) t μ a) (hc : ∀ t, Hit H (C t) t μ a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (X Y Z : U → L)
    (he : (∑ t, term ((w t:ℂ) • A t) (B t) (C t)) + ∑ i, term (X i) (Y i) (Z i) = 1) :
    (∑ t, w t) * (a^3 - r*μ^3) ≤ r + (1+μ*b^2) * ∑ i, growth (X i) (Y i) (Z i) := by
  refine le_trans ?_ (residual hD hE hH _ X Y Z he)
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [scaled,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hit hD.nonneg (ha t) (hb t) (hc t)) (hw t)

#print axioms residual
#print axioms correction
end
end GrowthOrbit
