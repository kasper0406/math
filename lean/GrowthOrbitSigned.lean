import GrowthOrbitDictionary

/-! A trace-sensitive dual estimate for arbitrary exact corrections. -/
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

def eval (P : M) (d : ℝ) (F : M) := (d:ℂ)*F.trace - 2*(Pᴴ * F).trace

theorem unit_test (P : M) (d e : ℝ)
    (ht : ∀ A B C : L, ‖A‖=1 → ‖B‖=1 → ‖C‖=1 → ‖eval P d (term A B C)‖ ≤ e)
    (A B C : L) : ‖eval P d (term A B C)‖ ≤ e * growth A B C := by
  by_cases hg : growth A B C = 0
  · have hh := norm_eq_zero.mp ((GrowthCut.term_norm A B C).trans hg)
    simp [hh,hg,eval]
  have ha : A ≠ 0 := fun h => hg (by simp [growth,h])
  have hb : B ≠ 0 := fun h => hg (by simp [growth,h])
  have hc : C ≠ 0 := fun h => hg (by simp [growth,h])
  have hs : eval P d (term A B C) = (growth A B C:ℂ) *
      eval P d (term (unitFactor A) (unitFactor B) (unitFactor C)) := by
    conv_lhs => rw [← rescale A B C ha hb hc]
    simp only [eval,Matrix.mul_smul,trace_smul,smul_eq_mul]
    ring!
  have hn : 0 ≤ growth A B C := by unfold growth; positivity
  rw [hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,mul_comm e]
  exact mul_le_mul_of_nonneg_left (ht _ _ _ (unit_norm _ ha) (unit_norm _ hb) (unit_norm _ hc)) hn

theorem signed (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    (F : M) (ht : F.trace = (1:M).trace) (d e : ℝ)
    (hp : ∀ A B C : L, ‖A‖=1 → ‖B‖=1 → ‖C‖=1 →
      ‖eval (probe D E H) d (term A B C)‖ ≤ e)
    (X Y Z : U → L) (he : F + ∑ i, term (X i) (Y i) (Z i) = 1) :
    2*(Complex.re ((probe D E H)ᴴ * F).trace - r) ≤ e * ∑ i, growth (X i) (Y i) (Z i) := by
  let P := probe D E H
  have hn : (∑ i, eval P d (term (X i) (Y i) (Z i))) =
      eval P d (∑ i, term (X i) (Y i) (Z i)) := by
    simp only [eval,trace_sum,Finset.mul_sum,sum_sub_distrib]
  have hu : ∑ i, term (X i) (Y i) (Z i) = 1-F := by rw [← he,add_sub_cancel_left]
  rw [hu,eval,trace_sub,ht,sub_self,mul_zero,Matrix.mul_sub,trace_sub] at hn
  have hs := (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
    (sum_le_sum (s:=univ) (fun i _ => unit_test P d e hp (X i) (Y i) (Z i))))
  rw [hn,← Finset.mul_sum] at hs
  norm_num [Complex.sub_re,Complex.mul_re,P] at hs
  have hu' := elementary hD hE hH
  simp at hu'
  linarith only [hs,hu']

#print axioms unit_test
#print axioms signed
end
end GrowthOrbit
