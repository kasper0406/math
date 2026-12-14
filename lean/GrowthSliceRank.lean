import GrowthSliceLift
import GrowthFractionRect

/-! The replicated coefficient spans have dimension at most n times
the corresponding vector spans. -/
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

def fiber (S : Finset τ) : Finset T := S ×ˢ univ

omit [Fintype τ] in
theorem dim_left (S : Finset τ) :
    dim (flat (lhs x)) (fiber S) ≤ n * dim (fun t => vec (x t)) S := by
  obtain ⟨P,_,hi,he,hf,_⟩ := projector (fun t => vec (x t)) S
  let Q := (1 : Matrix ι ι ℂ) ⊗ₖ P
  have hh : Q * Q = Q := by unfold Q; rw [← mul_kronecker_mul,Matrix.one_mul,hi]
  refine (dim_bound _ _ Q ?_).trans_eq ?_
  · rintro ⟨t,i,j⟩ ht
    have hu := hf t (mem_product.mp ht).1
    rw [show Q = (1 : Matrix ι ι ℂ) ⊗ₖ P from rfl,left_mul]
    have hm : P * x t = x t := by
      ext k l
      exact congrFun hu k
    ext ⟨a,b⟩
    simp [flat,lhs,hm]
  · have h := congrArg Complex.re (trace_rank Q hh)
    unfold Q at h ⊢
    rw [trace_kronecker,trace_one,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,he,Complex.natCast_re] at h
    exact h.symm

omit [Fintype τ] in
theorem dim_right (S : Finset τ) :
    dim (flat (rhs y)) (fiber S) ≤ n * dim (fun t => vec (y t)) S := by
  obtain ⟨P,_,hi,he,hf,_⟩ := projector (fun t => vec (y t)) S
  let Q := P ⊗ₖ (1 : Matrix ι ι ℂ)
  have hh : Q * Q = Q := by unfold Q; rw [← mul_kronecker_mul,Matrix.one_mul,hi]
  refine (dim_bound _ _ Q ?_).trans_eq ?_
  · rintro ⟨t,i,j⟩ ht
    have hu := hf t (mem_product.mp ht).1
    rw [show Q = P ⊗ₖ (1 : Matrix ι ι ℂ) from rfl,right_mul]
    have hm : P * y t = y t := by
      ext k l
      exact congrFun hu k
    ext ⟨a,b⟩
    simp [flat,rhs,hm]
  · have h := congrArg Complex.re (trace_rank Q hh)
    unfold Q at h ⊢
    rw [trace_kronecker,trace_one,mul_comm,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,he,Complex.natCast_re] at h
    exact h.symm

#print axioms dim_left
#print axioms dim_right
end
end GrowthSlice
