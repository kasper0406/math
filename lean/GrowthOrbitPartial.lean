import GrowthOrbitBudget

/-! A charge for each term retained inside a larger exact decomposition. -/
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

variable [DecidableEq K] {W : Type} [Fintype W]

theorem partial_bound (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    (d e : ℝ)
    (ht : ∀ A B C : L, ‖A‖=1 → ‖B‖=1 → ‖C‖=1 →
      ‖eval (probe D E H) d (term A B C)‖ ≤ e)
    (X Y Z : U → L) (F : M)
    (hi : F + ∑ i, term (X i) (Y i) (Z i) = 1) :
    d * ((Fintype.card K:ℝ)^3 - Complex.re F.trace) +
      2 * (Complex.re ((probe D E H)ᴴ * F).trace - r) ≤
      e * ∑ i, growth (X i) (Y i) (Z i) := by
  let P := probe D E H
  have ht' : (1:M).trace.re = (Fintype.card K:ℝ)^3 := by
    rw [trace_one,Complex.natCast_re,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    ring
  have hu : ∑ i, term (X i) (Y i) (Z i) = 1-F := by rw [← hi,add_sub_cancel_left]
  have hs := (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
    (sum_le_sum (s:=univ) (fun i _ => unit_test P d e ht (X i) (Y i) (Z i))))
  simp only [eval,sum_sub_distrib,← Finset.mul_sum,← trace_sum,hu,Matrix.mul_sub,
    trace_sub,Complex.sub_re,Complex.re_ofReal_mul,P] at hs
  rw [ht',show (2:ℂ)=1+1 by norm_num,add_mul,one_mul,Complex.add_re,Complex.sub_re] at hs
  linarith only [hs,elementary hD hE hH]

theorem retained (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b)
    {A B C : T → L} {a : ℝ} (ha : ∀ t, Hit D (A t) t μ a)
    (hb : ∀ t, Hit E (B t) t μ a) (hc : ∀ t, Hit H (C t) t μ a)
    (hr : ∀ t, (term (A t) (B t) (C t)).trace = 1)
    (d e : ℝ)
    (ht : ∀ X Y Z : L, ‖X‖=1 → ‖Y‖=1 → ‖Z‖=1 →
      ‖eval (probe D E H) d (term X Y Z)‖ ≤ e)
    (l : W → T) (w : W → ℝ) (hw : ∀ i, 0 ≤ w i) (X Y Z : U → L)
    (hi : (∑ i, term ((w i:ℂ) • A (l i)) (B (l i)) (C (l i))) +
      ∑ i, term (X i) (Y i) (Z i) = 1) :
    d * ((Fintype.card K:ℝ)^3 - ∑ i, w i) +
      2*((∑ i, w i)*(a^3 - r*μ^3)-r) ≤ e * ∑ i, growth (X i) (Y i) (Z i) := by
  refine le_trans ?_ (partial_bound hD hE hH d e ht X Y Z _ hi)
  simp only [scaled,trace_sum,trace_smul,hr,smul_eq_mul,mul_one,Complex.re_sum,Complex.ofReal_re]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by norm_num))
  rw [Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hit hD.nonneg (ha _) (hb _) (hc _)) (hw i)

#print axioms partial_bound
#print axioms retained
end
end GrowthOrbit
