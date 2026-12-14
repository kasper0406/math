import GrowthPackingBranch

/-! Any decomposition retaining the individual node outputs pays
for their absolute response to one common right input. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i : ℕ}

variable {τ : Type*} [Fintype τ]

def measure (b : Fin w → 𝕜) := Real.sqrt (∑ j, ‖b j‖^2)
def slope (b : Fin w → 𝕜) := ∑ j : Fin w, (j.val:𝕜)*b j

theorem signal (b : Fin w → 𝕜) : ‖slope b‖ ≤ Real.sqrt ((w:ℝ)^3) * measure b := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,RCLike.norm_natCast]
  unfold measure
  rw [← Real.sqrt_mul (by positivity)]
  have he : ∑ j : Fin w, (j.val:ℝ)^2 ≤ (w:ℝ)^3 := by
    refine le_trans (sum_le_sum (s:=univ) (fun j _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr j.isLt.le) 2)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right he (sum_nonneg (fun _ _ => sq_nonneg _))))

variable (a : ℕ → τ → 𝕜) (b : ℕ → τ → Fin w → 𝕜) (c : ℕ → τ → 𝕜)

def charge (k : ℕ) := ∑ t, ‖a k t‖ * measure (b k t) * ‖c k t‖

theorem branch_bound (k : ℕ) :
    ‖∑ t, a k t * slope (b k t) * c k t‖ ≤ Real.sqrt ((w:ℝ)^3) * charge a b c k := by
  unfold charge
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signal (b k t)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

theorem cost (hi : i ∈ targets w) (R : ℕ → 𝕜[X])
    (h : ∀ k ∈ nodes w d, ∑ t, a k t * slope (b k t) * c k t =
      (cleared w d i k (R k)).coeff 1) :
    (i:ℝ) * (2^d - 1) ≤ (w+d:ℕ) * (Real.sqrt ((w:ℝ)^3) * ∑ k ∈ nodes w d, charge a b c k) := by
  refine (exponential hi R d).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← h k hk]
  exact branch_bound a b c k

#print axioms signal
#print axioms branch_bound
#print axioms cost
end
end GrowthPacking
