import GrowthGadget

/-! Applying the block estimate directly to the matched equations
of an exact matrix multiplication formula. -/
namespace GrowthGadget
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- Row Euclidean norms summed over rows. -/
def rowSum (B : Matrix ι ι 𝕜) : ℝ := ∑ j, ‖Matrix.of fun _ : Unit => fun k => B j k‖

/-- Column Euclidean norms summed over columns. -/
def colSum (C : Matrix ι ι 𝕜) : ℝ := ∑ i, ‖Matrix.of fun _ : Unit => fun k => C k i‖

/-- Each pair of outer indices gives a full identity in the third wire.
Thus small joint row and column spread forces large coefficient growth. -/
theorem multiplication (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Fintype.card ι : ℝ)^9 ≤
      (∑ t, ‖A t‖ * (rowSum (B t) * colSum (C t)))^2 * Fintype.card τ := by
  let x := fun t => Matrix.of fun _ : Unit => fun h : ι × ι => A t h.1 h.2
  let y := fun t (h : ι × ι) => Matrix.of fun _ : Unit => fun k => star (B t h.2 k)
  let z := fun t (h : ι × ι) => Matrix.of fun _ : Unit => fun k => C t k h.1
  have he (h) : ∑ t, x t () h • ((y t h)ᴴ * z t h) = 1 := by
    obtain ⟨i,j⟩ := h
    ext k l
    have hu := congrArg (fun M => M (i,j,l) (i,j,k)) hid
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, x, y, z,
      Matrix.one_apply, term_apply, eq_comm] using hu
  have hx t : ‖x t‖ = ‖A t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [GrowthAlignment.rowSquare, Fintype.sum_prod_type, x]
  have hy t (h : ι × ι) :
      ‖y t h‖ = ‖Matrix.of fun _ : Unit => fun k => B t h.2 k‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [GrowthAlignment.rowSquare,y]
  have hc : cost x y z = ∑ t, ‖A t‖ * (rowSum (B t) * colSum (C t)) := by
    apply sum_congr rfl
    intro t _
    rw [← mul_sum, Fintype.sum_prod_type, hx, rowSum, colSum]
    simp only [hy, z, ← Finset.sum_mul, ← Finset.mul_sum]
  have hh := bound x y z he
  rw [hc, Fintype.card_prod, Nat.cast_mul,
    show (((Fintype.card ι : ℝ) * Fintype.card ι) * Fintype.card ι)^3 =
      (Fintype.card ι : ℝ)^9 by ring] at hh
  exact hh

/-- A direct lower bound when the weighted row and column spread
is controlled only on average. -/
theorem weighted (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (s : ℝ) (hs : (∑ t, ‖A t‖ * (rowSum (B t) * colSum (C t))) ≤
      s * ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) :
    (Fintype.card ι : ℝ)^9 ≤
      s^2 * (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖)^2 * Fintype.card τ := by
  rw [← mul_pow]
  exact (multiplication A B C hid).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold rowSum colSum; positivity) hs 2) (by positivity))

#print axioms multiplication
#print axioms weighted
end
end GrowthGadget
