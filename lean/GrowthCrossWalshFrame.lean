import GrowthConditionalLatin
import GrowthConditionalGain
import GrowthCircuitWalsh

/-! Walsh rotation for the sparse Latin-square obstruction. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι) (D : Matrix ι ι ℂ)

structure Frame (D : M) : Prop where
  rows : D * Dᵀ = 1
  real : Dᴴ = Dᵀ
  level : ∀ i j, D i j * D i j = (Fintype.card ι : ℂ)⁻¹

omit [AddCommGroup ι] in
theorem frame [Nonempty ι] (k : ℕ) (hk : Fintype.card ι = 2^k) :
    ∃ D : M, Frame D := by
  obtain ⟨X,hx⟩ := GrowthCircuit.walsh k hk
  let V : M := of fun i j => (X i j : ℂ)
  refine ⟨V,?_,?_,?_⟩
  · ext i j
    have hh := congrArg (fun Z => Z i j) hx.orth
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] at hh
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,V,of_apply]
    split_ifs at hh ⊢ <;> simpa using congrArg Complex.ofReal hh
  · ext i j
    simp [V]
  · intro i j
    have hn : n ≠ 0 := by positivity
    have hh := congrArg (fun Z => Z i i) hx.orth
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,ite_true,← sq] at hh
    have he : X i j ^ 2 = n⁻¹ := by
      by_contra ht
      have ha := sum_lt_sum (s:=univ) (fun l _ => hx.bound i l)
        ⟨j,mem_univ _,lt_of_le_of_ne (hx.bound i j) ht⟩
      rw [hh,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn] at ha
      exact lt_irrefl _ ha
    simp only [V,of_apply,← sq]
    simpa using congrArg Complex.ofReal he

omit [AddCommGroup ι] in
theorem columns (hD : Frame D) : Dᵀ * D = 1 := by
  have h : D * Dᵀ = 1 := hD.rows
  exact mul_eq_one_comm.mp h

omit [AddCommGroup ι] in
theorem orth (hD : Frame D) : GrowthTriple.Orth (D ⊗ₖ D) := by
  unfold GrowthTriple.Orth
  rw [conjTranspose_kronecker,hD.real,← mul_kronecker_mul,← mul_kronecker_mul,
    hD.rows,columns D hD,one_kronecker_one]
  exact ⟨rfl,rfl⟩

#print axioms frame
#print axioms orth
end
end GrowthCross.Walsh
