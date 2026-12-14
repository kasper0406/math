import GrowthPackingShared

/-! The decoder norm runs over the entire output array. A product
feeding many groups is charged only once. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}
variable {G τ : Type*} [Fintype G] [Fintype τ]

local notation "m" => (Fintype.card G : ℝ)

def decoder (w : ℕ) (x : G → ℕ → 𝕜) := Real.sqrt (∑ g, outer w (x g)^2)

theorem decoder_bound (x : G → ℕ → 𝕜) (hi : i ∈ targets w) :
    ∑ g, ‖x g i‖ ≤ Real.sqrt m * decoder w x := by
  have hh (g) : ‖x g i‖ ≤ 1 * outer w (x g) := by
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (single_le_sum (f:=fun i => ‖x g i‖^2)
      (fun _ _ => sq_nonneg _) hi)
  refine (sum_le_sum (fun g _ => hh g)).trans ?_
  simpa [decoder] using (Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : G => (1:ℝ))
    (fun g => outer w (x g)))

variable (a : τ → ℕ → 𝕜) (b : τ → ℕ → Fin w → 𝕜) (c : τ → G → ℕ → 𝕜)

def sharedPrice := ∑ t, outer w (a t) * innerSize (b t) * decoder w (c t)

theorem portions (hi : i ∈ targets w) :
    ∑ g, portion a b c g i ≤ (w:ℝ)^2 * (Real.sqrt m * sharedPrice a b c) := by
  have he : sizeFactor w = (w:ℝ)^2 := by
    rw [sizeFactor,← Real.sqrt_mul (Nat.cast_nonneg w),
      show (w:ℝ) * w^3 = ((w:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold portion sharedPrice
  rw [← Finset.mul_sum,he,sum_comm,Finset.mul_sum (a:=Real.sqrt m)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (decoder_bound (c t) hi)
    (by unfold outer innerSize; positivity)).trans_eq ?_
  ring

theorem shared_rate {u : G → ℕ → ℕ → 𝕜} (hu : Adaptive w d h u)
    (hf : Realizes a b c d u) (hw : w = d+2) (hd : 0 < d) (hh : 80 * (h-1) ≤ w) :
    (2:ℝ)^w ≤ (8 * d * ((w+d:ℕ):ℝ) *
      ((w:ℝ)^2 * (Real.sqrt m * sharedPrice a b c)))^2 :=
  adaptive_rate hu (limited a b c hf h) (fun _ hi => portions a b c hi) hw hd hh

#print axioms decoder_bound
#print axioms portions
#print axioms shared_rate
end
end GrowthPacking
