import GrowthBasisDiagonal
import GrowthCommon

/-! Exact multiplication passes the conditional budgets in all
outer bases. Each rotation preserves all individual growth costs. -/
namespace GrowthBasis
open Matrix GrowthExact GrowthConditional GrowthRecord Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ
local notation "U" => unitaryGroup ι ℂ
local notation "N" => (Fintype.card ι : ℝ)^3
local notation "R" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "G" => (∑ t, g t)

def AtBasis (V W : U) (q : τ × ι × ι → ℝ) :=
  Test (fun t => W.valᴴ * A t) (fun t => B t * V.val) (fun t => V.valᴴ * C t * W.val) q

def AllTests := ∀ V W : U, ∃ q, AtBasis A B C V W q

theorem norm_right (X : M) (V : U) : ‖X * V.val‖ = ‖X‖ := by
  have he := square_trace (X * V.val)
  have hv : V.val * V.valᴴ = 1 := V.property.2
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.val,hv,Matrix.one_mul,
    square_trace,RCLike.ofReal_inj] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

theorem norm_left (V : U) (X : M) : ‖V.valᴴ * X‖ = ‖X‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    norm_right,Matrix.frobenius_norm_conjTranspose]

omit [Fintype τ] in
theorem rotated_growth (V W : U) (t : τ) :
    growth (W.valᴴ * A t) (B t * V.val) (V.valᴴ * C t * W.val) = g t := by
  simp only [growth,norm_left,norm_right]

theorem exact_tests (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < (Fintype.card ι : ℝ)) : AllTests A B C := by
  intro V W
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have hw : W.valᴴ * W.val = 1 := W.property.1
  have he (t : τ) : term (W.valᴴ * A t) (B t * V.val) (V.valᴴ * C t * W.val) =
      (W.valᴴ ⊗ₖ ((1:M) ⊗ₖ V.valᴴ)) * term (A t) (B t) (C t) *
        (W.val ⊗ₖ ((1:M) ⊗ₖ V.val)) := by
    rw [term_act,GrowthGauge.right_action,Matrix.one_mul,Matrix.mul_one]
  have hr : ∑ t, term (W.valᴴ * A t) (B t * V.val) (V.valᴴ * C t * W.val) = 1 := by
    simp only [he,← Finset.sum_mul,← Finset.mul_sum,hid,Matrix.mul_one,← mul_kronecker_mul,
      hv,hw,one_kronecker_one]
  obtain ⟨q,hq⟩ := GrowthConditional.pair (fun t => W.valᴴ * A t) (fun t => B t * V.val)
    (fun t => V.valᴴ * C t * W.val) hr hn
  exact ⟨q,hq.1⟩

theorem caps {V W : U} {q : τ × ι × ι → ℝ} (h : AtBasis A B C V W q) :
    (∑ t, N * mass q t) = N ∧ (∀ t, 0 ≤ N * mass q t) ∧ (∀ t, N * mass q t ≤ g t) ∧
    ∀ t, Sparse (V.valᴴ * C t * W.val) → (N * mass q t)^3 ≤ (g t)^2 := by
  unfold AtBasis at h
  refine ⟨by rw [← Finset.mul_sum,total q h.total,mul_one],
    fun t => mul_nonneg h.positive.le (GrowthRecord.nonneg q h.nonnegative t),?_,?_⟩
  · intro t
    rw [← rotated_growth A B C V W t]
    exact charges h t
  intro t ht
  rw [← rotated_growth A B C V W t]
  exact label_cap _ _ _ h t ht

#print axioms exact_tests
#print axioms caps
end
end GrowthBasis
