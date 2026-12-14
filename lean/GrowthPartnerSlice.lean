import GrowthPartnerRepair

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype I] [DecidableEq I]
local notation "C" => Matrix I I 𝕜
local notation "Map" => Matrix J (I × I) 𝕜

def readout (X : Map) (A : τ → C) (t : τ) : V := X * GrowthSpreadNext.vec (A t)
def pair (Y Z : Map) (B D : τ → C) (t : τ) : V :=
  of fun i _ => readout Y B t i () * readout Z D t i ()

def squeeze (T : Matrix (J × J × J) Unit 𝕜) : M := of fun i j => T (i,j,j) ()

theorem squeeze_norm (T : Matrix (J × J × J) Unit 𝕜) : ‖squeeze T‖ ≤ ‖T‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [squeeze,rowSquare,Fintype.sum_prod_type,of_apply,Fintype.sum_unique]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    single_le_sum (f:=fun k => ‖T (i,j,k) ()‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)

omit [DecidableEq I] [Fintype J] in
theorem squeeze_batch (X Y Z : Map) (A B D : τ → C) (s : Finset τ) (d : ℝ) :
    squeeze ((X ⊗ₖ (Y ⊗ₖ Z))*block A B D s + (d:𝕜) • diagVec J 𝕜) =
      batch (readout X A) (pair Y Z B D) s + (d:𝕜) • (1:M) := by
  ext i j : 1
  simp only [squeeze,of_apply,block,Matrix.mul_sum,batch,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sum_apply,diagVec,and_self,Matrix.one_apply]
  congr 1
  apply sum_congr rfl
  intro t _
  simp only [Idx,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,column,of_apply,GrowthSpreadNext.vec,pair,
    readout,transpose_apply,Fintype.sum_unique,Finset.sum_mul]
  simp only [Finset.mul_sum]
  repeat' refine sum_congr rfl fun _ _ => ?_
  ring

variable [Fintype τ]

omit [DecidableEq I] in
theorem partner (X Y Z : Map) (A B D : τ → C) (s : Finset τ) {d a : ℝ}
    (hd : 0 ≤ d) (ha : 448 ≤ a)
    (h : ‖(X ⊗ₖ (Y ⊗ₖ Z))*block A B D s + (d:𝕜) • diagVec J 𝕜‖^2 ≤
      7 * (d^2 * q/a)) :
    Test (readout X A) (pair Y Z B D) s d := by
  apply repair _ _ _ hd
  rw [← squeeze_batch]
  apply (squeeze_norm _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have ha' : 0 < a := by linarith
  apply h.trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ d^2*q by positivity)]


#print axioms partner

end
end GrowthPartner
