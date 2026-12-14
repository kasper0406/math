import GrowthGridMass

/-! Control a polynomial near zero from low coefficients at both
endpoints. Truncation commutes with the estimates for one step. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}

def turn (p : K[X]) := p.comp (1-X)

theorem turn_turn (p : K[X]) : turn (turn p) = p := by
  simp [turn,comp_assoc,sub_comp]

theorem turn_deg (p : K[X]) : (turn p).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans (le_trans (Nat.mul_le_mul_left _ (natDegree_sub_le _ _)) ?_)
  simp

theorem turn_step (p : K[X]) :
    turn p = (turn p.divX - X * turn p.divX) + C (p.coeff 0) := by
  unfold turn
  conv_lhs => rw [← X_mul_divX_add p]
  rw [add_comp,mul_comp,X_comp,C_comp,sub_mul,one_mul]

theorem shift_le (hn : 0 < n) (h : 0 ≤ ρ) (p : K[X]) :
    mass ρ n (X*p) ≤ ρ * mass ρ n p := by
  cases n
  · omega
  rw [mass_shift]
  exact mul_le_mul_of_nonneg_left (mass_mono h p (Nat.le_succ _)) h

theorem turn_upper (hn : 0 < n) (h : 0 ≤ ρ) (p : K[X]) :
    mass ρ n (turn p) ≤ ‖p.coeff 0‖ + (1+ρ) * mass ρ n (turn p.divX) := by
  rw [turn_step]
  refine (mass_add h _ _ _).trans ?_
  rw [mass_const hn]
  linarith only [mass_sub h n (turn p.divX) (X*turn p.divX),shift_le hn h (turn p.divX)]

theorem unshift (hn : 0 < n) (p : K[X]) :
    mass (1/2) n (turn p.divX) ≤ 2 * mass (1/2) n (turn p) + 2 * ‖p.coeff 0‖ := by
  have he : turn p.divX = turn p - C (p.coeff 0) + X * turn p.divX := by
    conv_rhs => rw [turn_step]
    ring
  have hh := mass_add (by norm_num : (0:ℝ) ≤ 1/2) n (turn p - C (p.coeff 0)) (X * turn p.divX)
  rw [← he] at hh
  have h1 := mass_sub (by norm_num : (0:ℝ) ≤ 1/2) n (turn p) (C (p.coeff 0))
  rw [mass_const hn] at h1
  linarith only [hh,h1,shift_le hn (by norm_num : (0:ℝ) ≤ 1/2) (turn p.divX)]

theorem turn_bound (hn : 0 < n) (hp : p.natDegree < m) :
    mass (1/16) n (turn p) ≤ mass 2 m p := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [mass_succ]
    refine (turn_upper hn (by norm_num) p).trans (add_le_add le_rfl ?_)
    by_cases hm : m = 0
    · have h0 : p.divX = 0 := divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero (by omega))
      simp [hm,h0,turn,mass]
    exact mul_le_mul (by norm_num) (ih (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega))
      (mass_nn (by norm_num) _ _) (by norm_num)

theorem enlarge (m : ℕ) (p : K[X]) :
    mass 2 m p ≤ 4^m * mass (1/2) m p := by
  unfold mass
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (mem_range.mp hj).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [mul_left_comm,← mul_pow]
  norm_num

#print axioms turn_bound
#print axioms unshift
end
end GrowthGrid
