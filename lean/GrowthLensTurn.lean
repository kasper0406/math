import GrowthLens

/-! Partial transpose on the second physical factor followed by a wire
permutation. The target covariance turns into an identity. -/
namespace GrowthLens
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype σ]
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)

def shuffle (ι : Type) : Double ι × Double ι ≃ Double ι × Double ι where
  toFun := fun ⟨⟨⟨i,j⟩,k,l⟩,⟨m,o⟩,p,q⟩ => (((i,j),o,q),(m,p),k,l)
  invFun := fun ⟨⟨⟨i,j⟩,o,q⟩,⟨m,p⟩,k,l⟩ => (((i,j),k,l),(m,o),p,q)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def turn (X : U) : U :=
  Matrix.of fun i j => X ((shuffle ι) (i,j)).1 ((shuffle ι) (i,j)).2

theorem turn_norm (X : U) : ‖turn X‖^2 = ‖X‖^2 := by
  have he := (shuffle ι).sum_comp (fun a => ‖X a.1 a.2‖^2)
  simpa only [Fintype.sum_prod_type,turn,rowSquare,of_apply] using he

theorem turn_target : turn (T*Tᴴ) = (1:U) := by
  ext ⟨⟨i,j⟩,k,l⟩ ⟨⟨m,o⟩,p,q⟩ : 1
  simp [turn,shuffle,target,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_and,
    ite_mul]
  split_ifs <;> grind

theorem turn_residual (X : U) : ‖(1:U)-turn X‖^2 = ‖T*Tᴴ-X‖^2 := by
  rw [← turn_target,← turn_norm (T*Tᴴ-X)]
  rfl

def pair (t : τ) (s : σ) : Matrix D Unit 𝕜 :=
  Matrix.of fun a _ => unitFactor (B t) a.1.1 a.1.2 * star (unitFactor (G s) a.2.1 a.2.2)

def twist (s : σ) (t : τ) : Matrix D Unit 𝕜 :=
  Matrix.of fun a _ => unitFactor (F s) a.1.1 a.2.1 * star (unitFactor (C t) a.1.2 a.2.2)

omit [Fintype τ] [Fintype σ] in
theorem pair_le (t : τ) (s : σ) : ‖pair B G t s‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  calc
    _ = ‖unitFactor (B t)‖^2 * ‖unitFactor (G s)‖^2 := by
      simp only [rowSquare,Double,Fintype.sum_prod_type,pair,of_apply,norm_mul,norm_star,
        mul_pow,Fintype.sum_unique,← mul_sum,← sum_mul]
    _ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (unit_le _))).trans (pow_le_one₀ (norm_nonneg _) (unit_le _))

omit [Fintype τ] [Fintype σ] in
theorem twist_le (s : σ) (t : τ) : ‖twist C F s t‖ ≤ 1 := by
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (pair_le F C s t)
  simp only [rowSquare,Double,Fintype.sum_prod_type,pair,twist,of_apply,Fintype.sum_unique]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

theorem expand (H : Matrix τ σ 𝕜) :
    turn (Y*H*Zᴴ) = ∑ p : τ × σ, (H p.1 p.2 • pair B G p.1 p.2) * (twist C F p.2 p.1)ᴴ := by
  ext ⟨⟨i,j⟩,k,l⟩ ⟨⟨m,o⟩,p,q⟩ : 1
  simp only [turn,shuffle,Equiv.coe_fn_mk,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,
    frame,pair,twist,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul,
    conjTranspose_apply,star_mul,star_star,RCLike.ofReal_one,one_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms expand
#print axioms turn_residual
end
end GrowthLens
