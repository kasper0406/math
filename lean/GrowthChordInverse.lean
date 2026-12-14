import GrowthChordWindow

/-! An obstruction via a regularized spectral moment of the product frame. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset GrowthSpreadNext GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "γ" => (∑ t, g t)

/-- Reciprocal singular values, with zero singular values omitted. -/
def inverseSum (spec : τ → ℝ) := ∑ t, (Real.sqrt (spec t))⁻¹

theorem response_le {spec : τ → ℝ} (hn : ∀ i, 0 ≤ spec i) :
    responseSum spec 1 ≤ inverseSum spec := by
  refine sum_le_sum fun t _ => ?_
  rcases (hn t).eq_or_lt with hz | hp
  · simp [← hz]
  rw [← one_div (Real.sqrt _),div_le_div_iff₀ (by positivity) (by positivity)]
  have he := Real.sq_sqrt hp.le
  nlinarith only [he,sq_nonneg (spec t-Real.sqrt (spec t)),sq_nonneg (spec t-1),hp]

variable [DecidableEq τ]

/-- A smooth count of relevant modes. Suppression at both zero and infinity
keeps arbitrary tiny perturbations from dominating this statistic. -/
def count := responseSum (eig (frame B C (root A B C))) 1

/-- Average reciprocal singular value after scaling the mean squared
singular value to one for formulas without zero terms. -/
def inverseMean :=
  Real.sqrt (γ/r) * inverseSum (eig (frame B C (root A B C))) / r

/-- Same normalization with a bounded smooth response. -/
def regularized := Real.sqrt (γ/r) * count A B C / r

theorem compare : regularized A B C ≤ inverseMean A B C := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (response_le (eig_nn _)) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

theorem count_nn : 0 ≤ count A B C :=
  sum_nonneg fun _ _ => div_nonneg (eig_nn _ _) (by positivity)

theorem bound (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    n^5 ≤ 2*γ * count A B C := by
  simpa only [one_mul,← two_mul,count] using (weighted _ _ _ hid).response hn zero_lt_one

theorem penalty (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) (hr : 0 < r) :
    n^10 ≤ 4*γ*r^3*regularized A B C^2 := by
  have hg : 0 ≤ γ := sum_nonneg fun t _ => by unfold growth; positivity
  have hh := pow_le_pow_left₀ (by positivity) (bound A B C hid hn) 2
  rw [← pow_mul] at hh
  refine hh.trans_eq ?_
  rw [regularized,div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (div_nonneg hg hr.le)]
  field_simp
  ring

theorem inverse_penalty (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) (hr : 0 < r) :
    n^10 ≤ 4*γ*r^3*inverseMean A B C^2 := by
  have hg : 0 ≤ γ := sum_nonneg fun t _ => by unfold growth; positivity
  have hh : 0 ≤ regularized A B C := div_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (count_nn A B C)) hr.le
  exact (penalty A B C hid hn hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh (compare A B C) 2) (by positivity))

/-- If R^4 ≤ L n^9, a subpolynomial bound on the regularized moment
would give growth exponent at least 13/4. -/
theorem critical (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) (hr : 0 < r)
    {L : ℝ} (hL : r^4 ≤ L*n^9) :
    n^13 ≤ 256*γ^4*L^3*regularized A B C^8 := by
  have h := pow_le_pow_left₀ (by positivity) (penalty A B C hid hn hr) 4
  have hi := pow_le_pow_left₀ (by positivity) hL 3
  apply le_of_mul_le_mul_left _ (show 0 < n^27 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hi (show 0 ≤ γ^4*regularized A B C^8 by positivity)]

#print axioms bound
#print axioms penalty
#print axioms inverse_penalty
#print axioms critical
end
end GrowthChord
