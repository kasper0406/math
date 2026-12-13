import GrowthHigh
import GrowthLow

/-! Splitting the overlap of a restricted block with the full block. -/
namespace GrowthSplit
open Matrix Finset GrowthLow GrowthHigh
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {I J K τ : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype τ]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem block_sum (g : τ → ℝ) (A : Matrix I τ ℂ) (B : Matrix J τ ℂ) (C : Matrix K τ ℂ)
    (hg : ∀ t, 0 ≤ g t) :
    block g A B C = ∑ t, (g t : ℂ) • vecMulVec (A.col t) ((pair B C).col t) := by
  ext i ⟨j,k⟩ : 1
  simp only [block_apply g hg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Matrix.col, Matrix.transpose_apply, pair, Matrix.of_apply, RCLike.ofReal_eq_complex_ofReal]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem restricted_sum [DecidableEq τ] (T : Finset τ) (g : τ → ℝ)
    (A : Matrix I τ ℂ) (B : Matrix J τ ℂ) (C : Matrix K τ ℂ) (hg : ∀ t, 0 ≤ g t) :
    block (fun t => if t ∈ T then g t else 0) A B C =
      ∑ t ∈ T, (g t : ℂ) • vecMulVec (A.col t) ((pair B C).col t) := by
  rw [block_sum _ _ _ _ (fun t => by split; exact hg _; exact le_rfl)]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, zero_smul, sum_ite_mem,
    univ_inter]

omit [Fintype τ] in
private theorem pair_entry (B : Matrix J τ ℂ) (C : Matrix K τ ℂ)
    (Q : Matrix J J ℂ) (R : Matrix K K ℂ) (i j : τ) :
    (pair (Q*B) (R*C)).col j ⬝ᵥ star ((pair B C).col i) =
      (star (B.col i) ⬝ᵥ (Q *ᵥ B.col j)) * (star (C.col i) ⬝ᵥ (R *ᵥ C.col j)) := by
  change _ = (star (B.col i) ⬝ᵥ (Q*B).col j) * (star (C.col i) ⬝ᵥ (R*C).col j)
  simp only [dotProduct, Fintype.sum_prod_type, pair, Matrix.col, Matrix.transpose_apply, Matrix.of_apply,
    Pi.star_apply, star_mul]
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem block_pair [DecidableEq τ] (T : Finset τ) (g : τ → ℝ)
    (A : Matrix I τ ℂ) (B : Matrix J τ ℂ) (C : Matrix K τ ℂ)
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (R : Matrix K K ℂ) (hg : ∀ t, 0 ≤ g t) :
    (block g (P*A) (Q*B) (R*C) *
      (block (fun t => if t ∈ T then g t else 0) A B C)ᴴ).trace =
      ∑ i ∈ T, ∑ j, ((g i * g j : ℝ) : ℂ) *
        ((star (A.col i) ⬝ᵥ (P *ᵥ A.col j)) *
        ((star (B.col i) ⬝ᵥ (Q *ᵥ B.col j)) * (star (C.col i) ⬝ᵥ (R *ᵥ C.col j)))) := by
  rw [restricted_sum _ _ _ _ _ hg, block_sum _ _ _ _ hg, conjTranspose_sum, Matrix.mul_sum,
    trace_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.sum_mul, trace_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_vecMulVec,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, pair_entry,
    dotProduct_comm ((P*A).col j), Complex.ofReal_mul]
  have he : (P*A).col j = P *ᵥ A.col j := rfl
  rw [he]
  ring

/-- Pair the good block with the full block. Its low contribution is
controlled by the residual and its high contribution by two weighted
energies. Only the third projector is used in the pointwise estimate. -/
theorem split [DecidableEq τ] (T : Finset τ) (g r : τ → ℝ) (s : ℝ)
    (A : Matrix I τ ℂ) (B : Matrix J τ ℂ) (C : Matrix K τ ℂ)
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (R : Matrix K K ℂ)
    (hg : ∀ t, 0 ≤ g t) (hs : 0 ≤ s) (ha : Rᴴ=R) (hi : R*R=R)
    (hC : ∀ t, GrowthTranspose.mass (R *ᵥ (fun i => C i t)) ≤ r t)
    (ht : ∀ t ∈ T, r t ≤ s) :
    let S := block g A B C
    let W := block (fun t => if t ∈ T then g t else 0) A B C
    (W*Sᴴ).trace.re ≤
      ‖W‖ * ‖residual g A (P*A) B (Q*B) C (R*C)‖ +
      Real.sqrt (s * (energy T P g (fun t => Real.sqrt (r t)) (fun t i => A i t) *
        energy T Q g (fun t => Real.sqrt (r t)) (fun t i => B i t))) := by
  intro S W
  let V := block g (P*A) (Q*B) (R*C)
  have he := overlap_sq T P Q R g r A.col B.col C.col s hg hs ha hi
    (fun t h => (hC t).trans (ht t h)) hC
  rw [← block_pair T g A B C P Q R hg] at he
  have hh := (Complex.re_le_norm (V*Wᴴ).trace).trans (Real.le_sqrt_of_sq_le he)
  have hl := rectBound W (S-V)
  have hc : (V*Wᴴ).trace.re = (W*Vᴴ).trace.re := by
    have hc' : (V*Wᴴ)ᴴ = W*Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← hc', trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [hc] at hh
  have hid : (W*Sᴴ).trace.re = (W*(S-V)ᴴ).trace.re + (W*Vᴴ).trace.re := by
    rw [conjTranspose_sub, Matrix.mul_sub, trace_sub, Complex.sub_re, sub_add_cancel]
  rw [hid]
  exact add_le_add hl hh

#print axioms block_pair
#print axioms split
end
end GrowthSplit
