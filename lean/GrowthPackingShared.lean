import GrowthPackingAdaptiveRate

/-! Products are shared across all groups and all targets. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}
variable {G τ : Type*} [Fintype G] [Fintype τ]

def leftEval (w : ℕ) (x : ℕ → 𝕜) (P : 𝕜[X]) := ∑ j ∈ targets w, x j * eval (j:𝕜) P

theorem left_bound (x : ℕ → 𝕜) (P : 𝕜[X]) {Z : ℝ} (hz : 0 ≤ Z)
    (hp : ∀ j ∈ targets w, ‖eval (j:𝕜) P‖ ≤ Z) :
    ‖leftEval w x P‖ ≤ outer w x * (Real.sqrt w * Z) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  refine (sum_le_sum (s:=targets w) (fun j hj =>
    mul_le_mul_of_nonneg_left (hp j hj) (norm_nonneg (x j)))).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,targets,Nat.card_Ioc,Nat.sub_zero,
    Real.sqrt_mul (Nat.cast_nonneg w),Real.sqrt_sq hz]
  rfl

theorem right_bound (b : ℕ → Fin w → 𝕜) (hi : i ∈ targets w) :
    ‖slope (b i)‖ ≤ Real.sqrt ((w:ℝ)^3) * innerSize b := by
  refine (signal _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.le_sqrt_of_sq_le (single_le_sum (f:=fun i => measure (b i)^2)
    (fun _ _ => sq_nonneg _) hi)

variable (a : τ → ℕ → 𝕜) (b : τ → ℕ → Fin w → 𝕜) (c : τ → G → ℕ → 𝕜)

def sizeFactor (w : ℕ) := Real.sqrt w * Real.sqrt ((w:ℝ)^3)

def portion (g : G) (i : ℕ) :=
  sizeFactor w * ∑ t, outer w (a t) * innerSize (b t) * ‖c t g i‖

def Realizes (d : ℕ) (u : G → ℕ → ℕ → 𝕜) :=
  ∀ g, ∀ i ∈ targets w, ∀ P : 𝕜[X], P.natDegree < w →
    ∑ t, leftEval w (a t) P * slope (b t i) * c t g i = action w d i (u g i) P

omit [Fintype G] in
theorem limited {u : G → ℕ → ℕ → 𝕜} (hf : Realizes a b c d u) (h : ℕ) :
    ∀ i ∈ targets w, ∀ g, Limited w d h i (u g i) (portion a b c g i) := by
  intro i hi g
  constructor
  · unfold portion sizeFactor outer innerSize
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  intro P hp hb
  rw [← hf g i hi P hp]
  refine (norm_sum_le _ _).trans ?_
  rw [portion,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (left_bound (a t) P (sq_nonneg _) hb) (right_bound (b t) hi)
    (norm_nonneg _) (by unfold outer; positivity)) (norm_nonneg _)).trans_eq ?_
  unfold sizeFactor
  ring

#print axioms left_bound
#print axioms right_bound
#print axioms limited
end
end GrowthPacking
