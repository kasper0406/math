import GrowthSliceDefs

/-! Rotating a bilinear identity by two arbitrary unitaries leaves
all row and column energies equal to one. -/
namespace GrowthSlice
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "V" => Matrix ι Unit ℂ
local notation "U" => Matrix ι ι ℂ
variable (x y : τ → Matrix ι Unit ℂ) (L M X Y : Matrix ι ι ℂ)
  (hX : Orth X) (hY : Orth Y)
  (hid : ∑ t, x t * (y t)ᵀ = 1)
local notation "g" => (fun t => ‖x t‖ * ‖y t‖)


def vec (w : V) (i : ι) := w i ()

omit [DecidableEq ι] [Fintype ι] in
theorem unvec (w : V) : column (vec w) = w := by ext i j : 1; rfl

omit [DecidableEq ι] in
theorem norm_sq (w : V) : ∑ i, ‖vec w i‖^2 = ‖w‖^2 := by
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique,vec]

include hX in
theorem spin (w : V) : ∑ i, ‖(X *ᵥ vec w) i‖^2 = ‖w‖^2 := by
  rw [hX.energy,norm_sq]

include hX hY in
theorem rotated : Orth (X * Yᵀ) := by
  have hh : Orth Yᵀ := by
    have h1 := congrArg Matrix.transpose hY.1
    have h2 := congrArg Matrix.transpose hY.2
    rw [transpose_mul,transpose_one] at h1 h2
    exact ⟨h2,h1⟩
  unfold Orth
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ X,hX.1,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Yᵀ,hh.2,Matrix.one_mul]
  exact ⟨hh.1,hX.2⟩

def item (t : τ) (p : ι × ι) :=
  star ((X * Yᵀ) p.1 p.2) * ((X *ᵥ vec (x t)) p.1 * (Y *ᵥ vec (y t)) p.2)

include hid in
theorem exact (p : ι × ι) : ∑ t, item x y X Y t p = (↑(‖(X*Yᵀ) p.1 p.2‖^2):ℂ) := by
  have hh := congrArg (fun M => (X * M * Yᵀ) p.1 p.2) hid
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Matrix.mul_one] at hh
  have he (t : τ) : (X * (x t * (y t)ᵀ) * Yᵀ) p.1 p.2 =
      (X *ᵥ vec (x t)) p.1 * (Y *ᵥ vec (y t)) p.2 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← transpose_mul]
    simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_unique,vec,mulVec,dotProduct]
  simp_rw [he] at hh
  unfold item
  rw [← mul_sum,hh,mul_comm (star _),Complex.star_def,Complex.mul_conj,Complex.sq_norm]

include hX hY in
theorem response (u v : ι → ℂ) :
    ‖∑ p : ι × ι, star ((X*Yᵀ) p.1 p.2) * (u p.1 * v p.2)‖ ≤
      √(∑ i, ‖u i‖^2) * √(∑ i, ‖v i‖^2) := by
  let z := (X*Yᵀ)ᴴ *ᵥ u
  have he : ∑ p : ι × ι, star ((X*Yᵀ) p.1 p.2) * (u p.1 * v p.2) =
      ∑ i, z i * v i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [z,mulVec,dotProduct,conjTranspose_apply,Finset.sum_mul,mul_assoc]
  rw [he,← (rotated X Y hX hY).star.energy u]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  rw [← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖z i‖) (fun i => ‖v i‖))

#print axioms exact
#print axioms response
end
end GrowthSlice
