import GrowthTripleAdapt

/-! Multiplication in arbitrary orthonormal coordinates on the three
matrix spaces, retaining the ordering in GrowthExact.term. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

section Orthogonal
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem Orth.star {X : Matrix κ κ ℂ} (h : Orth X) : Orth Xᴴ := by
  unfold Orth
  rw [conjTranspose_conjTranspose]
  exact ⟨h.2,h.1⟩

theorem Orth.energy {X : Matrix κ κ ℂ} (h : Orth X) (x : κ → ℂ) :
    ∑ i, ‖(X *ᵥ x) i‖^2 = ∑ i, ‖x i‖^2 := by
  have he : ‖X * column x‖^2 = ‖column x‖^2 := by
    have hh := congrArg Complex.re (GrowthFrame.rect_trace (X * column x))
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (column x),trace_mul_comm,
      Matrix.mul_assoc,h.1,Matrix.mul_one,GrowthFrame.rect_trace] at hh
    exact hh.symm
  rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare] at he
  simp only [Fintype.sum_unique] at he
  exact he

theorem Orth.row {X : Matrix κ κ ℂ} (h : Orth X) (i : κ) :
    ∑ j, ‖X i j‖^2 = 1 := by
  have he := GrowthChord.diag_row X i
  rw [h.2,Matrix.one_apply_eq,RCLike.one_re] at he
  exact he.symm

end Orthogonal
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def target (p : D) : ℂ :=
  ∑ i, ∑ j, ∑ k, X p.1 (i,j) * (Y p.2.1 (j,k) * Z p.2.2 (k,i))

omit [DecidableEq ι] in
theorem target_rotate (a b c : I) : target X Y Z (a,b,c) = target Y Z X (b,c,a) := by
  unfold target
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem target_row (a b c : I) :
    target X Y Z (a,b,c) =
      (Y *ᵥ (fun jk : I => ∑ i, X a (i,jk.1) * Z c (jk.2,i))) b := by
  unfold target
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem energy (X : U) (hX : Orth X) (A : M) :
    ∑ i, ‖(X *ᵥ (fun p : I => A p.1 p.2)) i‖^2 = ‖A‖^2 := by
  rw [hX.energy,Fintype.sum_prod_type,GrowthAlignment.rowSquare]

#print axioms Orth.energy
#print axioms target_row
end
end GrowthTriple
