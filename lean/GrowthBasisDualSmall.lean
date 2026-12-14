import GrowthBasisDualRestricted

/-! A light dictionary of atoms, each with a small correlation against
the test input, has small total cubic moment. -/
namespace GrowthBasis.Dual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ

variable {D : τ → Matrix ι ι ℂ} {μ m : ℝ} (h : Frame D μ m)

include h in
theorem small (Z : M) (hz : ‖Z‖ = 1) (u : ℝ) (hu : 0 < u) (hm : 0 ≤ m)
    (ht : ∀ t, ‖((D t)ᴴ * Z).trace‖ ≤ u) :
    ∑ t, ‖((D t)ᴴ * Z).trace‖^3 ≤ u + Real.sqrt μ * m := by
  let x (t) := ((D t)ᴴ * Z).trace
  let W := ∑ t, weight (x t) • D t
  let S := ∑ t, ‖x t‖^3
  have he : (Wᴴ * Z).trace = (S:ℂ) := by
    simp only [W,conjTranspose_sum,Finset.sum_mul,trace_sum,conjTranspose_smul,
      Matrix.smul_mul,trace_smul,smul_eq_mul,S,Complex.ofReal_sum]
    exact sum_congr rfl fun t _ => weight_pair (x t)
  have hs : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hp := trace_bound W Z
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,hz,mul_one] at hp
  have hg := gram h (fun t => weight (x t))
  simp only [weight_norm] at hg

  have hd : (∑ t, (‖x t‖^2)^2) ≤ u * S := by
    rw [show S = ∑ t, ‖x t‖^3 from rfl,Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    have hj : ‖x t‖ ≤ u := ht t
    linarith only [mul_le_mul_of_nonneg_right hj (pow_nonneg (norm_nonneg (x t)) 3)]
  have hb : (∑ t, ‖x t‖^2)^2 ≤ m^2 := by
    have hu' := h.bessel Z
    rw [hz,one_pow,mul_one] at hu'
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hu' 2
  have hw : ‖W‖^2 ≤ u * S + μ*m^2 :=
    hg.trans (add_le_add hd (mul_le_mul_of_nonneg_left hb h.nonneg))
  have hr : 0 ≤ Real.sqrt μ * m := by positivity
  have hr' : μ*m^2 = (Real.sqrt μ * m)^2 := by rw [mul_pow,Real.sq_sqrt h.nonneg]
  change S ≤ _
  rcases le_or_gt S (Real.sqrt μ * m) with hle|hgt
  · exact hle.trans (le_add_of_nonneg_left hu.le)
  rw [hr'] at hw
  apply le_of_mul_le_mul_left _ (hr.trans_lt hgt)
  linarith only [pow_le_pow_left₀ hs hp 2,hw,mul_le_mul_of_nonneg_left hgt.le hr]

variable {E H : τ → Matrix ι ι ℂ}

theorem small_sum (hD : Frame D μ m) (hE : Frame E μ m) (hH : Frame H μ m)
    (A B C : M) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (u : ℝ) (hu : 0 < u) (hm : 0 ≤ m) (S : Finset τ)
    (hd : ∀ t ∈ S, ‖((D t)ᴴ * A).trace‖ ≤ u)
    (he : ∀ t ∈ S, ‖((E t)ᴴ * B).trace‖ ≤ u)
    (hh : ∀ t ∈ S, ‖((H t)ᴴ * C).trace‖ ≤ u) :
    ‖∑ t ∈ S, ((term (D t) (E t) (H t))ᴴ * term A B C).trace‖ ≤ u + Real.sqrt μ * m := by
  have h1 := small (restrict hD S) A ha u hu hm (fun t => hd _ t.property)
  have h2 := small (restrict hE S) B hb u hu hm (fun t => he _ t.property)
  have h3 := small (restrict hH S) C hc u hu hm (fun t => hh _ t.property)
  rw [← sum_attach S (fun t => ((term (D t) (E t) (H t))ᴴ * term A B C).trace)]
  refine (norm_sum_le _ _).trans ?_
  simp only [pairing,norm_mul]
  have hu' := holder (fun t : S => ‖((D t.val)ᴴ * A).trace‖)
    (fun t => ‖((E t.val)ᴴ * B).trace‖) (fun t => ‖((H t.val)ᴴ * C).trace‖)
    1 1 1 (u + Real.sqrt μ * m) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    zero_lt_one zero_lt_one zero_lt_one (by simpa using h1) (by simpa using h2) (by simpa using h3)
  simp only [mul_one] at hu'
  exact hu'

#print axioms small
#print axioms small_sum
end
end GrowthBasis.Dual
