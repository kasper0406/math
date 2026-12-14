import GrowthGridPeak

/-! Weighted sums of absolute coefficients, restricted to a prefix. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}

def mass (ρ : ℝ) (n : ℕ) (p : K[X]) := ∑ j ∈ range n, ‖p.coeff j‖ * ρ^j

theorem mass_nn (h : 0 ≤ ρ) (n : ℕ) (p : K[X]) : 0 ≤ mass ρ n p :=
  sum_nonneg fun _ _ => by positivity

theorem mass_succ (ρ : ℝ) (n : ℕ) (p : K[X]) :
    mass ρ (n+1) p = ‖p.coeff 0‖ + ρ * mass ρ n p.divX := by
  rw [mass,sum_range_succ',mass,Finset.mul_sum,add_comm,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_divX,pow_succ]; ring

theorem mass_add (h : 0 ≤ ρ) (n : ℕ) (p q : K[X]) :
    mass ρ n (p+q) ≤ mass ρ n p + mass ρ n q := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [coeff_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem mass_sub (h : 0 ≤ ρ) (n : ℕ) (p q : K[X]) :
    mass ρ n (p-q) ≤ mass ρ n p + mass ρ n q := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [coeff_sub,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem mass_const (h : 0 < n) (ρ : ℝ) (c : K) : mass ρ n (C c) = ‖c‖ := by
  cases n
  · omega
  rw [mass_succ,divX_C]
  simp [mass]

theorem mass_scale (ρ : ℝ) (n : ℕ) (c : K) (p : K[X]) :
    mass ρ n (C c*p) = ‖c‖ * mass ρ n p := by
  simp [mass,Finset.mul_sum,coeff_C_mul,norm_mul,mul_assoc]

theorem mass_shift (ρ : ℝ) (n : ℕ) (p : K[X]) :
    mass ρ (n+1) (X*p) = ρ * mass ρ n p := by
  rw [mass_succ,coeff_X_mul_zero,norm_zero,zero_add]
  have hh : (X*p).divX = p := by ext; rw [coeff_divX,coeff_X_mul]
  rw [hh]

theorem mass_mono (h : 0 ≤ ρ) (p : K[X]) (hn : m ≤ n) : mass ρ m p ≤ mass ρ n p :=
  sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => by positivity)

theorem mass_stable (hp : p.natDegree < n) (ρ : ℝ) : mass ρ (n+1) p = mass ρ n p := by
  rw [mass,sum_range_succ,coeff_eq_zero_of_natDegree_lt hp,norm_zero,zero_mul,add_zero]
  rfl

theorem mass_prefix (ha : 0 ≤ a) (hp : ∀ j < n, ‖p.coeff j‖ ≤ a) :
    mass (1/2) n p ≤ 2*a := by
  induction n generalizing p with
  | zero => simp [mass,ha]
  | succ n ih =>
    have hh := ih (p:=p.divX) (fun j hj => by rw [coeff_divX]; exact hp _ (by omega))
    rw [mass_succ]
    linarith only [hh,hp 0 (by omega)]

#print axioms mass_prefix
end
end GrowthGrid
