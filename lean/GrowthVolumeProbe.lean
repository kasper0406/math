import GrowthVolumeMap

/-! Local interpolation using the three separate families of residuals. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def probe (D : J → M) : Matrix J (ι × ι) 𝕜 := of fun j x => star (D j x.1 x.2)
def response (D M' : M) := (Dᴴ*M').trace

omit [DecidableEq J] in
theorem probe_norm (D : J → M) (h : ∀ i, ‖D i‖ ≤ 1) :
    ‖probe D‖^2 ≤ Fintype.card J := by
  rw [rowSquare]
  apply le_trans (b := ∑ _ : J, (1:ℝ))
  · apply sum_le_sum
    intro i _
    have hi : ‖D i‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h i)
    simpa only [rowSquare,Fintype.sum_prod_type,probe,of_apply,norm_star] using hi
  simp

omit [DecidableEq ι] in
theorem response_eq (D E : M) :
    response D E = ∑ x : ι × ι, star (D x.1 x.2) * E x.1 x.2 := by
  simp only [response,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq J] [Fintype J] in
theorem eval (D E F : J → M) (A B C : M) (j k l : J) :
    ((probe D ⊗ₖ (probe E ⊗ₖ probe F))*column A B C) (j,k,l) () =
      response (D j) A * (response (E k) B * response (F l) C) := by
  simp only [Matrix.mul_apply,Idx,Fintype.sum_prod_type,column,kronecker_apply,
    probe,of_apply,response_eq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  repeat' refine sum_congr rfl fun _ _ => ?_
  ring

variable {m : ℕ} (A : τ → Matrix ι ι 𝕜) (f : Fin (m+1) → τ)
    (P : Fin (m+1) → Matrix (ι × ι) (ι × ι) 𝕜)

def tests (a : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  (a i : 𝕜) • direction (P i) (A (f i))

theorem tests_norm (a : Fin (m+1) → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (i : Fin (m+1)) :
    ‖tests A f P a i‖ ≤ 1 := by
  rw [tests,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (h i).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i).2).trans (unit_le _)

theorem tests_eval (hp : ∀ i, Excludes (P i) A f i) (a : Fin (m+1) → ℝ) (i j : Fin (m+1)) :
    response (tests A f P a i) (A (f j)) =
      if i=j then (↑(a i * ‖applyP (P i) (A (f i))‖) : 𝕜) else 0 := by
  rw [response,tests,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    RCLike.star_def,RCLike.conj_ofReal]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl,dot_self _ (hp i).1,RCLike.ofReal_mul]
  rw [ite_eq_right he,compression _ (hp i).1 _ _ (fixed _ (hp i).1 _),(hp i).2 j (Ne.symm he),
    Matrix.mul_zero,trace_zero,mul_zero]

def diagVec (J : Type) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] [DecidableEq J] :
    Matrix (J × J × J) Unit 𝕜 := of fun x _ => if x.1=x.2.1 ∧ x.1=x.2.2 then 1 else 0

#print axioms tests_eval

end
end GrowthVolume
