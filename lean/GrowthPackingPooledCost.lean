import GrowthPackingPools

/-! Euclidean cost after pooling. Each product may mix all the
targets on its three legs, with a single charge per product. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

variable {G τ : Type*} [Fintype G] [Fintype τ]

def outer (w : ℕ) (a : ℕ → 𝕜) := Real.sqrt (∑ i ∈ targets w, ‖a i‖^2)
def innerSize (b : ℕ → Fin w → 𝕜) := Real.sqrt (∑ i ∈ targets w, measure (b i)^2)

theorem one_term (a : ℕ → 𝕜) (b : ℕ → Fin w → 𝕜) (c : ℕ → 𝕜) :
    ∑ i ∈ targets w, ‖a i‖ * measure (b i) * ‖c i‖ ≤
      outer w a * innerSize b * outer w c := by
  have hh (i : ℕ) (hi : i ∈ targets w) : measure (b i) ≤ innerSize b := by
    refine Real.le_sqrt_of_sq_le ?_
    exact single_le_sum (f:=fun i => measure (b i)^2) (fun _ _ => sq_nonneg _) hi
  have ht : ∑ i ∈ targets w, ‖a i‖ * ‖c i‖ ≤ outer w a * outer w c := by
    unfold outer
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [mul_right_comm (outer w a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hh i hi) (by positivity)

variable (a : G → τ → ℕ → 𝕜) (b : G → τ → ℕ → Fin w → 𝕜) (c : G → τ → ℕ → 𝕜)

def pooledPrice := ∑ g, ∑ t, outer w (a g t) * innerSize (b g t) * outer w (c g t)

theorem pooled_cost {u : G → ℕ → 𝕜} (hu : Groups w d h u) (R : ℕ → ℕ → 𝕜[X])
    (hf : ∀ g, ∀ i ∈ targets w, ∑ t, a g t i * slope (b g t i) * c g t i =
      ∑ k ∈ grid w d, u g k * (cleared w d i k (R i k)).coeff 1) :
    (2:ℝ)^d - 1 ≤ (d:ℝ) * (((w+d:ℕ):ℝ) * overhead (w+d) h ^ 2 *
      (Real.sqrt ((w:ℝ)^3) * pooledPrice a b c)) := by
  refine (pooled hu).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  rw [pooledPrice,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  have he (i) (hi : i ∈ targets w) : ‖response (rest w d) (u g) i‖ ≤
      Real.sqrt ((w:ℝ)^3) * ∑ t, ‖a g t i‖ * measure (b g t i) * ‖c g t i‖ := by
    rw [recover_response hi (R i),← hf g i hi]
    exact branch_bound (fun j t => a g t j) (fun j t => b g t j) (fun j t => c g t j) i
  refine (sum_le_sum he).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => one_term (a g t) (b g t) (c g t))
    (Real.sqrt_nonneg _)

#print axioms one_term
#print axioms pooled_cost
end
end GrowthPacking
