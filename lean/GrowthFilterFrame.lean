import GrowthFilterRanks

/-! No volume-preserving test can contract the columns of a complete
orthonormal basis on geometric average. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ

def unit (j : I) : M := Matrix.of fun a b => if (a,b) = j then 1 else 0

theorem unit_norm (j : I) : ‖unit j‖ = 1 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [GrowthAlignment.rowSquare,← Fintype.sum_prod_type
    (fun p : I => ‖unit j p.1 p.2‖^2)]
  rw [sum_eq_single j]
  · simp [unit]
  · intro i _ h; simp [unit,h]
  · simp

theorem basis (L : U) (hl : ‖L.det‖ = 1) :
    ∃ b : I → ℝ, (∑ j, b j) = 0 ∧
      ∀ j, exp (b j) ≤ ‖L * column (flat unit j)‖ := by
  obtain ⟨X,a,hX,ha,hx⟩ := spectral L hl
  have hc (j : I) : ∑ i, ‖X i j‖^2 = 1 := by
    simpa using hX.star.row j
  let b := fun j => ∑ i, ‖X i j‖^2 * a i
  refine ⟨b,?_,fun j => ?_⟩
  · unfold b
    rw [sum_comm]
    simp only [← sum_mul,hX.row,one_mul,ha]
  have hunit : X *ᵥ flat unit j = fun i => X i j := by
    ext i
    simp [mulVec,flat,unit,dotProduct]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hx,sq_sqrt (by positivity),hunit]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow]
  have hf (i) :
      ‖X i j‖^2 * ((2 * (a i - b j) + 1) * exp (b j)^2) ≤ exp (a i)^2 * ‖X i j‖^2 := by
    rw [mul_comm (exp (a i)^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (sq_nonneg _))
    rw [sq,← exp_add,← exp_add,sq,← exp_add]
    exact le_of_eq (by ring_nf)
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => hf i))
  have hg (i) : ‖X i j‖^2 * (2 * (a i - b j) + 1) =
      2 * (‖X i j‖^2 * a i) + ‖X i j‖^2 * (1 - 2 * b j) := by ring
  simp only [← mul_assoc,← sum_mul]
  simp only [hg,← sum_mul,sum_add_distrib,← mul_sum,hc]
  unfold b
  exact le_of_eq (by ring)

#print axioms unit_norm
#print axioms basis

end
end GrowthFilter
