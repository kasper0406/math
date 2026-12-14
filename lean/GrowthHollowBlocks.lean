import GrowthHollowBand
import Mathlib.Data.Matrix.Block

/-! Two summands for a whole collection of compensated bands. -/
namespace GrowthHollow
open Matrix GrowthExact GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ]


variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*}
    [∀ j, Fintype (I j)]

theorem block_norm (A : ∀ j, Matrix (I j) (I j) 𝕜) :
    ‖blockDiagonal' A‖^2 = ∑ j, ‖A j‖^2 := by
  simp only [rowSquare,← univ_sigma_univ,Finset.sum_sigma]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single j]
  · simp [blockDiagonal'_apply_eq]
  · intro l hl
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hl)]

variable [∀ j, DecidableEq (I j)]

theorem block_nil (A : ∀ j, Matrix (I j) (I j) 𝕜) (ha : ∀ j, IsNilpotent (A j)) :
    IsNilpotent (blockDiagonal' A) := by
  choose n hn using (show ∀ j, ∃ n : ℕ, (A j)^n = 0 from ha)
  have he : A ^ univ.sup n = 0 := by
    funext j
    rw [Pi.pow_apply]
    exact pow_eq_zero_of_le (le_sup (mem_univ j)) (hn j)
  exact ⟨univ.sup n,by rw [← blockDiagonal'_pow,he,blockDiagonal'_zero]⟩

def blocks (a : ∀ j, I j → 𝕜) := blockDiagonal' fun j => diagonal (a j)

theorem simultaneous (a d : ∀ j, I j → 𝕜) (k : J → ℕ)
    (hk : ∀ j, Fintype.card (I j) = 2^(k j)) (δ : J → ℝ)
    (hδ : ∀ j, 0 < δ j) (hd : ∀ j i, δ j ≤ ‖d j i‖)
    (ht : ∀ j, ∑ i, a j i * d j i = 0) :
    ∃ B C : Matrix (Σ j, I j) (Σ j, I j) 𝕜, B+C=blocks a ∧
      IsNilpotent (B * blocks d) ∧ IsNilpotent (C * blocks d) ∧
      ‖B‖^2 + ‖C‖^2 ≤ ∑ j, ‖diagonal (a j) * diagonal (d j)‖^2 / (δ j)^2 := by
  choose B C he hb hc hs using
    fun j => band (a j) (d j) (k j) (hk j) (δ j) (hδ j) (hd j) (ht j)
  refine ⟨blockDiagonal' B,blockDiagonal' C,?_,?_,?_,?_⟩
  · rw [← blockDiagonal'_add]
    exact congrArg blockDiagonal' (funext he)
  · unfold blocks
    rw [← blockDiagonal'_mul]
    exact block_nil _ hb
  · unfold blocks
    rw [← blockDiagonal'_mul]
    exact block_nil _ hc
  · rw [block_norm,block_norm,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [le_div_iff₀ (pow_pos (hδ j) 2),mul_comm]
    exact hs j

end
end GrowthHollow
