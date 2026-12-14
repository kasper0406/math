import GrowthTripleTarget

/-! Marginal squares remain exactly n in every triple of orthonormal
coordinate systems. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))


theorem sparseRow (hZ : Orth Z) (x : ι → ℂ) (k : ι) :
    ∑ c, ‖∑ i, x i * Z c (k,i)‖^2 = ∑ i, ‖x i‖^2 := by
  let v : I → ℂ := fun p => if p.1=k then x p.2 else 0
  have he (c) : (Z *ᵥ v) c = ∑ i, x i * Z c (k,i) := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,v,mul_ite,mul_zero,
      ← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl («g»:=fun c => ‖(Z *ᵥ v) c‖^2) (fun c _ => by rw [he]),hZ.energy,
    Fintype.sum_prod_type]
  rw [sum_eq_single k]
  · simp [v]
  · intro j _ hj
    simp [v,hj]
  simp

theorem balanced_left (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) (a : I) :
    ∑ b, ∑ c, ‖target X Y Z (a,b,c)‖^2 = n := by
  have he (c) : ∑ b, ‖target X Y Z (a,b,c)‖^2 =
      ∑ j, ∑ k, ‖∑ i, X a (i,j) * Z c (k,i)‖^2 := by
    simp_rw [target_row]
    rw [hY.energy,Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [he]
  have hu (j : ι) : ∑ c, ∑ k, ‖∑ i, X a (i,j) * Z c (k,i)‖^2 =
      n * ∑ i, ‖X a (i,j)‖^2 := by
    rw [sum_comm]
    have hh (k) := sparseRow Z hZ (fun i => X a (i,j)) k
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [hu]
  rw [← mul_sum,sum_comm,← Fintype.sum_prod_type (fun p : I => ‖X a p‖^2),hX.row,mul_one]

theorem balanced (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) :
    Balanced (fun p => ‖target X Y Z p‖^2) n := by
  refine ⟨balanced_left X Y Z hX hY hZ,?_,?_⟩
  · intro j
    simp_rw [target_rotate X Y Z]
    rw [sum_comm]
    exact balanced_left Y Z X hY hZ hX j
  · intro k
    simp_rw [target_rotate X Y Z,target_rotate Y Z X]
    exact balanced_left Z X Y hZ hX hY k

#print axioms balanced
end
end GrowthTriple
