import GrowthOrbitCritical

/-! A bound on the absolute sum of all individual responses, valid for
every exact formula. It does not prescribe any of its coefficients. -/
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

theorem absolute (P : M) (d e : ℝ) (hd : 0 ≤ d) (he : d ≤ e)
    (ht : ∀ A B C : L, ‖A‖=1 → ‖B‖=1 → ‖C‖=1 → ‖eval P d (term A B C)‖ ≤ e)
    (A B C : L) :
    |Complex.re (Pᴴ * term A B C).trace| ≤ Complex.re (Pᴴ * term A B C).trace +
      e * growth A B C - d * Complex.re (term A B C).trace := by
  refine abs_le.mpr ⟨?_,?_⟩
  · have hh := (Complex.re_le_norm _).trans (unit_test P d e ht A B C)
    rw [eval,Complex.sub_re,Complex.re_ofReal_mul,show (2:ℂ) = 1+1 by norm_num,
      add_mul,one_mul,Complex.add_re] at hh
    linarith only [hh]
  have hu : Complex.re (term A B C).trace ≤ growth A B C := GrowthCut.tri A B C
  linarith only [mul_le_mul_of_nonneg_left hu hd,
    mul_le_mul_of_nonneg_right he (by unfold growth; positivity : 0 ≤ growth A B C)]

theorem aggregate (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    (d e : ℝ) (hd : 0 ≤ d) (he : d ≤ e)
    (ht : ∀ A B C : L, ‖A‖=1 → ‖B‖=1 → ‖C‖=1 →
      ‖eval (probe D E H) d (term A B C)‖ ≤ e)
    (X Y Z : U → L) (hi : ∑ i, term (X i) (Y i) (Z i) = 1) :
    ∑ i, |Complex.re ((probe D E H)ᴴ * term (X i) (Y i) (Z i)).trace| ≤
      r + e * (∑ i, growth (X i) (Y i) (Z i)) - d * (Fintype.card K:ℝ)^3 := by
  refine (sum_le_sum (s:=univ) (fun i _ =>
    absolute _ d e hd he ht (X i) (Y i) (Z i))).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Complex.re_sum,← Complex.re_sum,← trace_sum,← trace_sum,← Matrix.mul_sum,hi,
    trace_one,Fintype.card_prod,Fintype.card_prod]
  rw [Complex.natCast_re,Nat.cast_mul,Nat.cast_mul]
  linarith only [elementary hD hE hH]

#print axioms absolute
#print axioms aggregate
end
end GrowthOrbit
