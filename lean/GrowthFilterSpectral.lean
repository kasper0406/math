import GrowthFilterMid

/-! Spectral coordinates of a general filter and its zero-sum log stretches. -/
namespace GrowthFilter
open Matrix GrowthFrame GrowthTriple Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix κ κ ℂ
local notation "X" => Matrix κ Unit ℂ

omit [DecidableEq κ] in
theorem col (U : M) (x : κ → ℂ) : U * column x = column (U *ᵥ x) := rfl

omit [DecidableEq κ] in
theorem col_norm (U : M) (x : κ → ℂ) :
    ‖U * column x‖ = √(∑ i, ‖(U *ᵥ x) i‖^2) := by
  rw [← sqrt_sq (norm_nonneg (U*column x)),GrowthAlignment.rowSquare,col]
  simp only [Fintype.sum_unique]
  rfl

theorem spectral (P : M) (hp : ‖P.det‖ = 1) :
    ∃ (U : M) (a : κ → ℝ), Orth U ∧ (∑ i, a i) = 0 ∧
      ∀ x : κ → ℂ, ‖P * column x‖ =
        √(∑ i, ‖(exp (a i) : ℂ) * (U *ᵥ x) i‖^2) := by
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := root P hp
  have hh : B.IsHermitian := h₁
  let U : M := (hh.eigenvectorUnitary : M)ᴴ
  have hu : Orth U := by
    unfold Orth U
    rw [conjTranspose_conjTranspose]
    exact ⟨hh.eigenvectorUnitary.property.2,hh.eigenvectorUnitary.property.1⟩
  let l := hh.eigenvalues
  have he : U * B = diagonal (fun i => (l i : ℂ)) * U := by
    have hg : U * B * Uᴴ = diagonal (fun i => (l i : ℂ)) := by
      unfold U
      rw [conjTranspose_conjTranspose]
      have h := hh.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at h
      exact h
    rw [← hg,Matrix.mul_assoc (U*B),hu.1,Matrix.mul_one]
  have hl (i) : 0 ≤ l i := (nonneg_iff_posSemidef.mp h₂).eigenvalues_nonneg i
  have ht : ∏ i, l i = 1 := by
    rw [hh.det_eq_prod_eigenvalues,norm_prod] at h₄
    refine Eq.trans ?_ h₄
    exact prod_congr rfl fun i _ => (RCLike.norm_ofReal _).trans (abs_of_nonneg (hl i)) |>.symm
  have hn (i) : 0 < l i := lt_of_le_of_ne (hl i) (by
    intro hz
    exact one_ne_zero (ht.symm.trans (prod_eq_zero (mem_univ i) hz.symm)))
  refine ⟨U,fun i => log (l i),hu,?_,fun x => ?_⟩
  · rw [← log_prod (fun i _ => (hn i).ne'),ht,log_one]
  have hx : ‖P*column x‖ = ‖(U*B)*column x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [length,length,conjTranspose_mul,Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc Uᴴ,hu.1,
      Matrix.one_mul,h₁,h₃]
  rw [hx,he,col_norm]
  simp only [← mulVec_mulVec,exp_log (hn _)]
  simp [mulVec,dotProduct,diagonal_apply]

#print axioms spectral

end
end GrowthFilter
