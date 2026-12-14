import GrowthGridReflect

/-! A large coefficient already occurs in the low-degree prefix. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {S A : Finset ℝ} {i k : ℝ} {w h d r : ℕ}

theorem middle (n : ℕ) : (2:ℝ)^n ≤ (n+1:ℝ) * n.choose (n/2) := by
  have hh := sum_le_sum (s:=range (n+1)) (fun j _ => Nat.choose_le_middle j n)
  rw [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul] at hh
  exact_mod_cast hh

theorem upper (a : ℝ → ℝ) (S : Finset ℝ) (r : ℕ) {b : ℝ}
    (hb : ∀ j ≤ 2*r, |(poly a S).coeff j| ≤ b) :
    energy a S r ≤ ((2*r+1:ℕ):ℝ)*b^2 := by
  have hm (j : ℕ) : |(poly (-a) S).coeff j| = |(poly a S).coeff j| := by
    rw [mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (le_abs_self _).trans ?_
  rw [energy,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,coeff_mul,
    Finset.Nat.antidiagonal_eq_map,sum_map]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ range (2*r+1)) :
      |(poly a S).coeff j * (poly (-a) S).coeff (2*r-j)| ≤ b^2 := by
    rw [abs_mul,hm,pow_two]
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_le_mul (hb j hj') (hb _ (Nat.sub_le _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hb j hj'))
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem peak (a : ℝ → ℝ) (hs : A ⊆ S) (ha : ∀ j ∈ A, 1 ≤ (a j)^2) :
    ∃ j ≤ A.card, (2:ℝ)^A.card ≤ ((A.card:ℝ)+1)^2 * ((poly a S).coeff j)^2 := by
  obtain ⟨j,hj,hm⟩ := (range (A.card+1)).exists_max_image
    (fun j => |(poly a S).coeff j|) ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  have h1 := (lower a hs ha (A.card/2)).trans (upper a S (A.card/2)
    (fun l hl => hm l (mem_range.mpr (by omega))))
  rw [sq_abs] at h1
  have h2 : ((2*(A.card/2)+1:ℕ):ℝ) ≤ A.card+1 := by exact_mod_cast (show
    2*(A.card/2)+1 ≤ A.card+1 by omega)
  rw [pow_two ((A.card:ℝ)+1),mul_assoc]
  exact (middle _).trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) (by positivity))

#print axioms upper
#print axioms peak
end
end GrowthGrid
