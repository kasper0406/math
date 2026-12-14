import GrowthBasisDualGram

/-! Pair the input with a quadratic combination of the atoms. The
diagonal Gram terms cost a fourth moment and the remaining cross
terms are controlled by coherence and the Bessel estimate. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

variable {D : τ → Matrix ι ι ℂ} {μ m : ℝ} (h : Frame D μ m)

theorem solve {s r μ m : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ μ)
    (h : s^2 ≤ (r*s + μ*(m*r^2)^2)*r^2) :
    s ≤ (1+μ*m^2)*r^3 := by
  rcases le_or_gt s (r^3) with hle|hgt
  · linarith only [hle,mul_nonneg (mul_nonneg hu (sq_nonneg m)) (pow_nonneg hr 3)]
  have hs := (pow_nonneg hr 3).trans_lt hgt
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,mul_le_mul_of_nonneg_left hgt.le
    (mul_nonneg (mul_nonneg hu (sq_nonneg m)) (pow_nonneg hr 3))]

include h in
theorem cubic (Z : M) :
    ∑ t, ‖((D t)ᴴ * Z).trace‖^3 ≤ (1+μ*m^2)*‖Z‖^3 := by
  let x (t) := ((D t)ᴴ * Z).trace
  let W := ∑ t, weight (x t) • D t
  let S := ∑ t, ‖x t‖^3
  have he : (Wᴴ * Z).trace = (S:ℂ) := by
    simp only [W,conjTranspose_sum,Finset.sum_mul,trace_sum,conjTranspose_smul,
      Matrix.smul_mul,trace_smul,smul_eq_mul,S,Complex.ofReal_sum]
    exact sum_congr rfl fun t _ => weight_pair (x t)
  have hs : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hp := trace_bound W Z
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hp
  have hg := gram h (fun t => weight (x t))
  simp only [weight_norm] at hg
  have hx (t) : ‖x t‖ ≤ ‖Z‖ := (trace_bound _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h.unit t))
  have hd : (∑ t, (‖x t‖^2)^2) ≤ ‖Z‖ * S := by
    rw [show S = ∑ t, ‖x t‖^3 from rfl,Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (hx t) (pow_nonneg (norm_nonneg (x t)) 3)]
  have hb : (∑ t, ‖x t‖^2)^2 ≤ (m*‖Z‖^2)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (h.bessel Z) 2
  have hw : ‖W‖^2 ≤ ‖Z‖ * S + μ*(m*‖Z‖^2)^2 :=
    hg.trans (add_le_add hd (mul_le_mul_of_nonneg_left hb h.nonneg))
  apply solve (norm_nonneg _) h.nonneg
  have hu := pow_le_pow_left₀ hs hp 2
  rw [mul_pow] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

#print axioms solve
#print axioms cubic
end
end GrowthBasis.Dual
