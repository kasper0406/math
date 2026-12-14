import GrowthLensSparse

/-! Spectral coordinates of a coefficient matrix, with the exact
Frobenius weight of each coordinate after applying the physical frame. -/
namespace GrowthLens
open Matrix GrowthFrame GrowthAlignment GrowthChord Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I K τ : Type*}
  [Fintype I] [Fintype K] [Fintype τ] [DecidableEq τ]

theorem physical (Y : Matrix K τ 𝕜) (W : Matrix τ I 𝕜) :
    ‖Y*W‖^2 = ∑ t, eig Y t * mass Y W t := by
  have he : Y * W = (Y*basis Y) * ((basis Y)ᴴ * W) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (basis Y),GrowthChord.unitary,Matrix.one_mul]
  have hm := congrArg Matrix.conjTranspose he
  have h := congrArg RCLike.re (rect_trace (Y*W))
  rw [RCLike.ofReal_re] at h
  rw [← h,trace_mul_comm,hm,conjTranspose_mul,
    Matrix.mul_assoc,transformed,trace_mul_comm,Matrix.mul_assoc]
  simp only [trace,diag_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [diagonal_mul,RCLike.re_ofReal_mul,diag_row]
  rfl

variable (Y : Matrix K τ 𝕜) (H : Matrix τ τ 𝕜)

def modes := (basis Y)ᴴ * H * basis Y

def energy (i j : τ) : ℝ := eig Y i * eig Y j * ‖modes Y H i j‖^2

theorem energy_nn (i j : τ) : 0 ≤ energy Y H i j :=
  mul_nonneg (mul_nonneg (eig_nn _ _) (eig_nn _ _)) (sq_nonneg _)

theorem energy_swap (i j : τ) : energy Y Hᴴ j i = energy Y H i j := by
  have hm : modes Y Hᴴ = (modes Y H)ᴴ := by
    rw [modes,modes,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [energy,energy,hm,conjTranspose_apply,norm_star,mul_comm (eig Y j)]

theorem row_energy (i : τ) :
    (∑ j, energy Y H i j) = eig Y i * mass Y (H*Yᴴ) i := by
  let V := ((basis Y)ᴴ * H).submatrix (fun _ : Unit => i) id
  have he : mass Y (H*Yᴴ) i = ‖Y*Vᴴ‖^2 := by
    rw [← frobenius_norm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      rowSquare,Fintype.sum_unique,mass,← Matrix.mul_assoc]
    rfl
  have hm (j : τ) : mass Y Vᴴ j = ‖modes Y H i j‖^2 := by
    rw [mass,← conjTranspose_mul,Fintype.sum_unique,conjTranspose_apply,norm_star]
    rfl
  rw [he,physical,mul_sum]
  exact sum_congr rfl fun j _ => by rw [hm,energy,mul_assoc]

theorem energy_sum :
    ‖Y*H*Yᴴ‖^2 = ∑ i, ∑ j, energy Y H i j := by
  rw [Matrix.mul_assoc,physical]
  exact sum_congr rfl fun i _ => (row_energy Y H i).symm

theorem modes_norm :
    (∑ i, ∑ j, ‖modes Y H i j‖^2) = ‖H‖^2 := by
  rw [← rowSquare,modes,← frobenius_norm_conjTranspose,conjTranspose_mul,change_basis,
    frobenius_norm_conjTranspose,change_basis]

theorem margin (W : Matrix τ I 𝕜) [DecidableEq I] {d : ℝ}
    (hw : (Y * W)ᴴ * (Y * W) = (d:𝕜) • 1) (i : τ) :
    (∑ j, energy Y (W*Wᴴ) i j) = d * (eig Y i * mass Y W i) := by
  rw [row_energy,Matrix.mul_assoc W Wᴴ,← conjTranspose_mul]
  have hm : mass Y (W*(Y*W)ᴴ) i = d * mass Y W i := by
    let V := (basis Y)ᴴ*W
    simp only [mass,← diag_row,← Matrix.mul_assoc (basis Y)ᴴ W]
    change RCLike.re ((V*(Y*W)ᴴ*(V*(Y*W)ᴴ)ᴴ) i i) = d * RCLike.re ((V*Vᴴ) i i)
    rw [conjTranspose_mul V _,conjTranspose_conjTranspose,Matrix.mul_assoc V,← Matrix.mul_assoc
      (Y*W)ᴴ,hw,Matrix.smul_mul,Matrix.one_mul, Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
      RCLike.re_ofReal_mul]
  rw [hm,mul_left_comm]

#print axioms margin
#print axioms energy_sum
end
end GrowthLens
