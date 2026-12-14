import GrowthGridReverse

/-! A quantitative two-point interpolation estimate on a small disk.
The part controlled at the far endpoint is exponentially attenuated. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}

theorem strip (hn : 0 < n) (hp : p.natDegree < d+n)
    (ha : 0 ≤ a) (hc : ∀ j < d, ‖p.coeff j‖ ≤ a) :
    mass (1/16) (d+n) p ≤
      2*a + (1/8:ℝ)^d * 4^n * (mass (1/2) n (turn p) + 2*a) := by
  induction d generalizing p with
  | zero =>
    simp only [zero_add,pow_zero,one_mul] at hp ⊢
    have he := (turn_bound hn ((turn_deg p).trans_lt hp)).trans (enlarge n _)
    rw [turn_turn] at he
    linarith only [he,ha,mul_nonneg (by positivity : 0 ≤ (4:ℝ)^n) ha]
  | succ d ih =>
    have hh := ih (p:=p.divX) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (fun j hj => by rw [coeff_divX]; exact hc _ (by omega))
    have ht := hc 0 (by omega)
    have h1 := mul_le_mul_of_nonneg_left (unshift hn p)
      (show 0 ≤ (1/8:ℝ)^d*4^n by positivity)
    have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ (1/8:ℝ)^d*4^n by positivity)
    rw [show d+1+n=d+n+1 by omega,mass_succ,pow_succ]
    linarith only [hh,ht,ha,h1,h2]

theorem hermite (hn : 0 < n) (hp : p.natDegree < n+n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ j < n, ‖p.coeff j‖ ≤ a) (ht : ∀ j < n, ‖(turn p).coeff j‖ ≤ b) :
    mass (1/16) (n+n) p ≤ 2*a + (1/2:ℝ)^n * (2*b+2*a) := by
  have he := strip hn hp ha hc
  rw [← mul_pow,show (1/8:ℝ)*4=1/2 by norm_num] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mass_prefix hb ht) le_rfl) (by positivity)))

#print axioms strip
#print axioms hermite
end
end GrowthGrid
