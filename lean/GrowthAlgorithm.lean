import GrowthPenalty

/-! The exactness assumption in terms of actual input and output
matrices. The linear forms are bilinear in their entries over ℂ, with
no conjugation. Output matrices are in the usual row-column order. -/
namespace GrowthAlgorithm
open Matrix GrowthExact GrowthPenalty Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [Fintype τ]

def form (A X : Matrix ι ι 𝕜) : 𝕜 := ∑ i, ∑ j, A i j * X i j

def Computes (A B C : τ → Matrix ι ι 𝕜) : Prop :=
  ∀ X Y : Matrix ι ι 𝕜, ∑ t, (form (A t) X * form (B t) Y) • C t = X * Y

variable [DecidableEq ι]

theorem test (A : Matrix ι ι 𝕜) (i j : ι) :
    form A (Matrix.single i j 1) = A i j := by
  simp [form,Matrix.single_apply,ite_and]

theorem coefficients (A B C : τ → Matrix ι ι 𝕜) (h : Computes A B C) :
    ∑ t, term (A t) (B t) (C t)ᵀ = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,q⟩ : 1
  have he := congrArg (fun M => M l k) (h (Matrix.single i m 1) (Matrix.single j q 1))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,test,mul_assoc] at he
  simp only [Matrix.sum_apply,term_apply,transpose_apply,he]
  by_cases h : m = j
  · subst j
    simp [single_mul_single_same,Matrix.single_apply,Matrix.one_apply,eq_comm (a := q)]
  · simp [single_mul_single_of_ne _ _ _ _ h,Ne.symm h]

omit [DecidableEq ι] in
theorem expansion (A B C : τ → Matrix ι ι 𝕜) (X Y : Matrix ι ι 𝕜) (l k : ι) :
    (∑ t, (form (A t) X * form (B t) Y) • C t) l k =
      ∑ i, ∑ m, ∑ j, ∑ q, (∑ t, term (A t) (B t) (C t)ᵀ) (i,j,k) (l,m,q) * X i m * Y j q := by
  simp only [form,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,transpose_apply,
    sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro t _
  ring

theorem computes_iff (A B C : τ → Matrix ι ι 𝕜) :
    Computes A B C ↔ ∑ t, term (A t) (B t) (C t)ᵀ = 1 := by
  refine ⟨coefficients A B C,?_⟩
  intro h X Y
  ext l k : 1
  rw [expansion,h,Matrix.mul_apply]
  simp [Matrix.one_apply,ite_and,ite_mul]

theorem tradeoff_complex
    (A B C : τ → Matrix ι ι ℂ) (h : Computes A B C)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^17 ≤ R^2 * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^5 := by
  simpa only [frobenius_norm_transpose] using
    GrowthPenalty.penalty_complex A B (fun t => (C t)ᵀ)
      (coefficients A B C h) R hr hn hsmall hsize

theorem budget_complex
    (A B C : τ → Matrix ι ι ℂ) (h : Computes A B C)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8)
    (L : ℝ) (hL : R^4 ≤ L * (Fintype.card ι : ℝ)^9) :
    (Fintype.card ι : ℝ)^25 ≤ L * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^10 := by
  simpa only [frobenius_norm_transpose] using
    GrowthPenalty.nineFourths_complex A B (fun t => (C t)ᵀ)
      (coefficients A B C h) R hr hn hsmall hsize L hL

theorem tradeoff_real
    (A B C : τ → Matrix ι ι ℝ) (h : Computes A B C)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^17 ≤ R^2 * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^5 := by
  simpa only [frobenius_norm_transpose] using
    GrowthPenalty.penalty_real A B (fun t => (C t)ᵀ)
      (coefficients A B C h) R hr hn hsmall hsize

theorem budget_real
    (A B C : τ → Matrix ι ι ℝ) (h : Computes A B C)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8)
    (L : ℝ) (hL : R^4 ≤ L * (Fintype.card ι : ℝ)^9) :
    (Fintype.card ι : ℝ)^25 ≤ L * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^10 := by
  simpa only [frobenius_norm_transpose] using
    GrowthPenalty.nineFourths_real A B (fun t => (C t)ᵀ)
      (coefficients A B C h) R hr hn hsmall hsize L hL

#print axioms computes_iff
#print axioms tradeoff_real
#print axioms tradeoff_complex
#print axioms budget_real
#print axioms budget_complex
end
end GrowthAlgorithm
