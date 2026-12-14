import GrowthPulseAnchor

/-! Exact matched coefficients alone provide a lower bound for the sum of
the real traces of the anchored matrices. -/
namespace GrowthPulse
open Finset Matrix
noncomputable section

variable {H A : Type} [Fintype A] [Fintype H] [DecidableEq H]
  {X Y Z : A → Matrix H H ℂ} {a : ℝ}
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card A:ℝ)
local notation "β" => (S*a)⁻¹
local notation "C" => starRingEnd ℂ

omit [DecidableEq H] in
theorem aligned (X Y : A → Matrix H H ℂ) (i k : H) :
    (∑ h, ∑ j, RCLike.re (response X Y i j k i j k h)) =
      S⁻¹ * ∑ s, ‖(X s * Y s) i k‖^2 := by
  simp only [← map_sum,response,← Finset.mul_sum]
  rw [show (∑ h, ∑ j, ∑ s, X s i j * Y s j k * C (X s i h * Y s h k)) =
      ∑ s, (X s * Y s) i k * C ((X s * Y s) i k) by
        simp_rw [Matrix.mul_apply,map_sum,Finset.mul_sum,Finset.sum_mul]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm]
  simp only [RCLike.mul_conj,← RCLike.ofReal_pow,← RCLike.ofReal_sum]
  rw [← Complex.ofReal_inv]
  exact RCLike.re_ofReal_mul _ _ |>.trans (by rw [RCLike.ofReal_re]; rfl)

omit [DecidableEq H] in
theorem totals (X Y : A → Matrix H H ℂ) :
    (∑ h, RCLike.re (anchor X Y h).trace) =
      ∑ i, ∑ k, S⁻¹ * ∑ s, ‖(X s * Y s) i k‖^2 := by
  simp only [← aligned,trace,diag_apply,anchor,of_apply,map_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem signal [Nonempty A] (hu : GrowthCircuit.Uniform a X Y Z) (i k : H) :
    (n*β)^2 ≤ S⁻¹ * ∑ s, ‖(X s * Y s) i k‖^2 := by
  have ha := hu.1
  have he : (a:ℂ) * ∑ s, (X s * Y s) i k * Z s k i = (n:ℂ) := by
    have hh := sum_congr (s₁:=univ) rfl (fun j _ => hu.game i j k i j k)
    simp only [ite_true,and_self,sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at hh
    simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simpa using hh
  have hh : n ≤ a * ∑ s, ‖(X s * Y s) i k‖ := by
    have ht := congrArg norm he
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at ht
    rw [← ht]
    apply mul_le_mul_of_nonneg_left _ ha.le
    refine (norm_sum_le _ _).trans ?_
    exact sum_le_sum fun s _ => by rw [norm_mul,hu.2.2.2.2.1,mul_one]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun s => ‖(X s * Y s) i k‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  have hb : n^2 ≤ a^2 * (S * ∑ s, ‖(X s * Y s) i k‖^2) := by
    have hv := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have hs : 0 < S := by positivity
  convert mul_le_mul_of_nonneg_right hb (sq_nonneg β) using 1
  · ring
  field_simp

theorem trace_lower [Nonempty A] (hu : GrowthCircuit.Uniform a X Y Z) :
    n^4 * β^2 ≤ ∑ h, RCLike.re (anchor X Y h).trace := by
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun k _ => signal hu i k
  rw [totals]
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_trans (le_of_eq (by ring)) hh

#print axioms aligned
#print axioms trace_lower
end
end GrowthPulse
