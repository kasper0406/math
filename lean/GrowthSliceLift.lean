import GrowthFusionGeometry
import GrowthSliceFrame
import GrowthFilterFrame

/-! Lift an identity resolution into a full multiplication formula.
Only the two free wire labels have to be discarded at the end. -/
namespace GrowthSlice
open Matrix GrowthTriple GrowthExact GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "V" => Matrix ι Unit ℂ
local notation "U" => Matrix ι ι ℂ
local notation "I" => ι × ι
local notation "T" => τ × ι × ι
variable (x y : τ → Matrix ι Unit ℂ) (L M : Matrix ι ι ℂ)
  (hid : ∑ t, x t * (y t)ᵀ = 1)
local notation "g" => (fun t => ‖x t‖ * ‖y t‖)

def lhs (t : T) : Matrix ι ι ℂ := of fun i j => if i=t.2.1 then x t.1 j () else 0
def rhs (t : T) : Matrix ι ι ℂ := of fun i j => if j=t.2.2 then y t.1 i () else 0
def out (t : T) : Matrix ι ι ℂ := GrowthFilter.unit (t.2.2,t.2.1)

include hid in
theorem lift_exact : ∑ t : T, term (lhs x t) (rhs y t) (out t) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,r⟩
  have he := congrArg (fun A => A m j) hid
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_unique,transpose_apply,one_apply] at he
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,lhs,rhs,out,GrowthFilter.unit,
    of_apply,Fintype.sum_prod_type,ite_mul,mul_ite,mul_zero,zero_mul,mul_one,
    sum_ite_eq,mem_univ,ite_true,Prod.mk.injEq,ite_and,← ite_sum_zero,
    show (∑ a, x a m () * y a j ()) =
      (if m=j then 1 else 0) from he]
  split_ifs <;> grind

omit [Fintype τ] in
theorem left_mul (t : T) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ L) *ᵥ flat (lhs x) t =
      flat (lhs (fun a => L * x a)) t := by
  ext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,one_apply,flat,lhs,
    of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,Matrix.mul_apply,
    mul_ite,mul_zero,← ite_sum_zero]

omit [Fintype τ] in
theorem right_mul (t : T) :
    (M ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ flat (rhs y) t =
      flat (rhs (fun a => M * y a)) t := by
  ext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,one_apply,flat,rhs,
    of_apply,ite_mul,mul_one,zero_mul,sum_ite_eq',mem_univ,ite_true,Matrix.mul_apply,
    mul_ite,mul_zero,← ite_sum_zero]

omit [Fintype τ] in
theorem price (t : T) :
    growth (lhs x t) (rhs y t) (out t) = g t.1 := by
  have ha : ‖lhs x t‖ = ‖x t.1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [GrowthAlignment.rowSquare,lhs,apply_ite norm,ite_pow]
  have hb : ‖rhs y t‖ = ‖y t.1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [GrowthAlignment.rowSquare,rhs,apply_ite norm,ite_pow]
  rw [growth,ha,hb,out,GrowthFilter.unit_norm,mul_one]

omit [Fintype τ] in
theorem filtered (t : T) :
    GrowthFilter.cost (lhs x) (rhs y) out (1 ⊗ₖ L) (M ⊗ₖ 1) 1 t = cost x y L M t.1 := by
  have he (A : Matrix I I ℂ) (v : I → ℂ) :
      A * column v = column (A *ᵥ v) := by ext i j; rfl
  have hh := (GrowthFilter.original (lhs (fun a => L * x a))
    (rhs (fun a => M * y a)) out t).trans (price _ _ _)
  simp only [GrowthFilter.cost,Matrix.one_mul] at hh ⊢
  rw [he,he,left_mul,right_mul]
  exact hh

#print axioms lift_exact
#print axioms left_mul
#print axioms right_mul
#print axioms price
#print axioms filtered
end
end GrowthSlice
