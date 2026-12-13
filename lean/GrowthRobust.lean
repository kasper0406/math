import GrowthQuantitative
import GrowthError

/-! A quantitative tradeoff for approximate bilinear algorithms. The
error is the unnormalized Frobenius norm of the coefficient tensor. -/
namespace GrowthQuantitative
open GrowthExact Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def weight (n R : ℝ) :=
  Real.sqrt (n^3) + (Real.sqrt (n^3) + Real.sqrt R)/(6 + Real.sqrt (12*R))

theorem trace_error (Y : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜) :
    (Fintype.card ι : ℝ)^3 - RCLike.re Y.trace ≤
      Real.sqrt ((Fintype.card ι : ℝ)^3) * ‖Y - 1‖ := by
  let I : Matrix (ι × ι × ι) (ι × ι × ι) 𝕜 := 1
  have he : RCLike.re I.trace = (Fintype.card ι : ℝ)^3 := by
    unfold I
    rw [trace_one,RCLike.natCast_re,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    ring
  have hnorm : ‖I‖ = Real.sqrt ((Fintype.card ι : ℝ)^3) := by
    rw [← he, ← GrowthSpan.projection_norm_sq I conjTranspose_one (Matrix.one_mul _),
      Real.sqrt_sq (norm_nonneg _)]
  have h := GrowthCut.trace_bound I (1-Y)
  rw [hnorm,norm_sub_rev,show I * (1-Y) = 1-Y from Matrix.one_mul _,
      trace_sub,map_sub] at h
  exact he ▸ h

theorem Bound.explicit {n R G : ℝ} (h : Bound n R G) (hn : 1 ≤ n) (hr : n^2 ≤ R)
    (hu : 2*R ≤ n^3) :
    n^3 + n^3 / (256 * Real.sqrt R) ≤ G := by
  exact le_sub_iff_add_le'.mp (GrowthSum.penalty _ _ _ _ hn hr rfl (by linarith) h.1 h.2)

/-- The penalty survives a perturbation. No assumption on the actual
trace, support or coefficient accuracy is needed. -/
theorem robust_penalty (A B C : τ → Matrix ι ι 𝕜)
    (hn : 1 ≤ Fintype.card ι) (hr : Fintype.card ι ^ 2 ≤ Fintype.card τ)
    (hu : 2 * Fintype.card τ ≤ Fintype.card ι ^ 3) :
    (Fintype.card ι : ℝ)^3 + (Fintype.card ι : ℝ)^3 / (256 * Real.sqrt (Fintype.card τ))
      ≤ (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + weight (Fintype.card ι) (Fintype.card τ) *
        ‖(∑ t, term (A t) (B t) (C t)) - 1‖ := by
  apply Bound.explicit _ (by exact_mod_cast hn) (by exact_mod_cast hr) (by exact_mod_cast hu)
  obtain ⟨hS,h⟩ := approximate A B C _ rfl
  exact GrowthError.sharp _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by positivity) (norm_nonneg _) hS (trace_error _) h

/-- If the sum of the real parts at the required entries is exact, the
error enters with a dimension-independent coefficient. -/
theorem trace_penalty (A B C : τ → Matrix ι ι 𝕜)
    (hn : 1 ≤ Fintype.card ι) (hr : Fintype.card ι ^ 2 ≤ Fintype.card τ)
    (hu : 2 * Fintype.card τ ≤ Fintype.card ι ^ 3)
    (ht : RCLike.re (∑ t, term (A t) (B t) (C t)).trace = (Fintype.card ι : ℝ)^3) :
    (Fintype.card ι : ℝ)^3 + (Fintype.card ι : ℝ)^3 / (256 * Real.sqrt (Fintype.card τ))
      ≤ (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + ‖(∑ t, term (A t) (B t) (C t)) - 1‖ := by
  apply Bound.explicit _ (by exact_mod_cast hn) (by exact_mod_cast hr) (by exact_mod_cast hu)
  have he := approximate A B C _ rfl
  simp only [Estimate,ht] at he
  exact GrowthError.exact_trace _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by positivity) (norm_nonneg _) he.1 he.2

/-- Polynomial form at the nine-fourths budget, allowing a multiplicative
slack L in the fourth power of the count. No asymptotic notation is used. -/
theorem nineFourths (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 1 ≤ Fintype.card ι) (hu : 2 * Fintype.card τ ≤ Fintype.card ι ^ 3)
    (L : ℝ) (hl : (Fintype.card τ : ℝ)^4 ≤ L * (Fintype.card ι : ℝ)^9) :
    (Fintype.card ι : ℝ)^15 ≤
      L * (256 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^8 := by
  let n : ℝ := Fintype.card ι
  let r : ℝ := Fintype.card τ
  let d := (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - n^3
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hr : n^2 ≤ r := by unfold n r; exact_mod_cast budget A B C hid
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have he : n^3 / (256 * Real.sqrt r) ≤ d :=
    le_sub_iff_add_le'.mpr (penalty A B C hid hn hu)
  have he' : n^3 ≤ d * (256 * Real.sqrt r) := (div_le_iff₀ (by positivity)).mp he
  have hp := pow_le_pow_left₀ (by positivity) he' 8
  change r^4 ≤ L * n^9 at hl
  change n^15 ≤ L * (256 * d)^8
  apply le_of_mul_le_mul_left _ (show 0 < n^9 by positivity)
  calc
    _ = (n^3)^8 := by ring
    _ ≤ _ := hp
    _ = (256*d)^8 * ((Real.sqrt r)^2)^4 := by ring
    _ ≤ (256*d)^8 * (L * n^9) := by
      rw [Real.sq_sqrt hr0.le]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

#print axioms nineFourths
#print axioms trace_error
#print axioms robust_penalty
#print axioms trace_penalty
end
end GrowthQuantitative
