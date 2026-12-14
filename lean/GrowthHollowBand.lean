import GrowthHollow

/-! Pull back a nilpotent split through a well-conditioned channel.
The inequality uses the norm of the actual product, so the estimate can
be summed over bands with very different scales. -/
namespace GrowthHollow
open Matrix GrowthExact GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ]


theorem diag_lower (A : Matrix ι ι 𝕜)
    (d : ι → 𝕜) (δ : ℝ) (hd : ∀ i, δ ≤ ‖d i‖) (hδ : 0 ≤ δ) :
    δ^2 * ‖A‖^2 ≤ ‖A * diagonal d‖^2 := by
  rw [rowSquare,rowSquare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_diagonal,norm_mul,mul_pow,mul_comm (δ^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ (hd j) 2) (sq_nonneg _)

theorem pullback (A : Matrix ι ι 𝕜) (d : ι → 𝕜)
    (δ : ℝ) (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖d i‖)
    (N M : Matrix ι ι 𝕜) (he : N+M=A * diagonal d)
    (hn : IsNilpotent N) (hm : IsNilpotent M)
    (hs : ‖N‖^2 + ‖M‖^2 = ‖A * diagonal d‖^2) :
    ∃ B C : Matrix ι ι 𝕜, B+C=A ∧ IsNilpotent (B * diagonal d) ∧
      IsNilpotent (C * diagonal d) ∧
      δ^2 * (‖B‖^2 + ‖C‖^2) ≤ ‖A * diagonal d‖^2 := by
  let D := diagonal (fun i => (d i)⁻¹)
  have h (i) : d i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hd i))
  have hl : D * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    simp [h]
  have hr : diagonal d * D = 1 := mul_eq_one_comm.mp hl
  refine ⟨N * D, M * D, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.add_mul,he,Matrix.mul_assoc,hr,Matrix.mul_one]
  · rwa [Matrix.mul_assoc,hl,Matrix.mul_one]
  · rwa [Matrix.mul_assoc,hl,Matrix.mul_one]
  · have hb := diag_lower (N * D) d δ hd hδ.le
    have hc := diag_lower (M * D) d δ hd hδ.le
    rw [Matrix.mul_assoc,hl,Matrix.mul_one] at hb hc
    rw [mul_add,← hs]
    exact add_le_add hb hc

/-- Two first factors suffice on an entire dyadic diagonal band. -/
theorem band (a d : ι → 𝕜) (k : ℕ) (hk : Fintype.card ι = 2^k)
    (δ : ℝ) (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖d i‖) (ht : ∑ i, a i * d i = 0) :
    ∃ B C : Matrix ι ι 𝕜, B+C=diagonal a ∧ IsNilpotent (B * diagonal d) ∧
      IsNilpotent (C * diagonal d) ∧
      δ^2 * (‖B‖^2 + ‖C‖^2) ≤ ‖diagonal a * diagonal d‖^2 := by
  obtain ⟨N,M,he,hn,hm,hs⟩ := (dyadic k hk).split (fun i => a i * d i) ht
  apply pullback _ _ _ hδ hd N M _ hn hm
  · rwa [diagonal_mul_diagonal]
  · rwa [diagonal_mul_diagonal]

end
end GrowthHollow
