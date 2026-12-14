import GrowthChordInverse

/-! A half moment controlled by the unsquared lengths of the coefficient rows. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I K τ : Type*}
  [Fintype I] [Fintype K] [Fintype τ] [DecidableEq τ]

variable (Y : Matrix K τ 𝕜) (W : Matrix τ I 𝕜)

def middle : Matrix τ τ 𝕜 := diagonal (fun i => (Real.sqrt (eig Y i) : 𝕜))
def half : Matrix τ τ 𝕜 := basis Y * middle Y * (basis Y)ᴴ

omit [Fintype I] in
theorem half_sq : (half Y)ᴴ * half Y = Yᴴ*Y := by
  have hh : (basis Y)ᴴ*basis Y = 1 := (ps Y).isHermitian.eigenvectorUnitary.property.1
  have hd : (middle Y)ᴴ * middle Y = (Y*basis Y)ᴴ * (Y*basis Y) := by
    rw [spectrum,middle,diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1
    funext t
    simp only [Pi.star_apply,RCLike.star_def,RCLike.conj_ofReal,← RCLike.ofReal_mul,
      Real.mul_self_sqrt (eig_nn Y t)]
  rw [half,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basis Y)ᴴ (basis Y),hh,Matrix.one_mul,
    ← Matrix.mul_assoc (middle Y)ᴴ,hd,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [unitary,Matrix.mul_one,← Matrix.mul_assoc (basis Y),unitary,Matrix.one_mul]

theorem half_trace :
    ∑ i, Real.sqrt (eig Y i)*mass Y W i = RCLike.re ((half Y * W)*Wᴴ).trace := by
  rw [half,Matrix.mul_assoc _ (basis Y)ᴴ W,Matrix.mul_assoc,Matrix.mul_assoc,
    trace_mul_comm (basis Y)]
  have he : Wᴴ * basis Y = ((basis Y)ᴴ*W)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,he]
  simp only [trace,diag_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [middle,diagonal_mul,RCLike.re_ofReal_mul,diag_row]
  rfl

variable [DecidableEq I]

theorem row_cap (Z : Matrix τ I 𝕜) {d : ℝ} (hd : 0 ≤ d)
    (hz : Zᴴ*Z = (d:𝕜) • (1 : Matrix I I 𝕜)) (i : τ) :
    ∑ j, ‖Z i j‖^2 ≤ d := by
  let L := (1 : Matrix τ τ 𝕜).submatrix (fun _ : Unit => i) id
  have hc : Cap d Zᴴ := by
    unfold Cap
    rw [conjTranspose_conjTranspose,hz,sub_self]
    exact PosSemidef.zero
  have h := leftAction hd hc Lᴴ
  have he : ‖L‖^2 = 1 := by
    simp [rowSquare,L,Matrix.one_apply,apply_ite norm,ite_pow]
  have hw : L*Z = Z.submatrix (fun _ : Unit => i) id := by
    ext x j
    simp [L,Matrix.mul_apply,Matrix.one_apply]
  rw [← conjTranspose_mul,frobenius_norm_conjTranspose,frobenius_norm_conjTranspose,he,
    mul_one,hw,rowSquare,Fintype.sum_unique] at h
  exact h

theorem half_bound {d : ℝ} (hd : 0 ≤ d)
    (hid : (Y*W)ᴴ*(Y*W) = (d:𝕜) • (1 : Matrix I I 𝕜))
    (p : τ → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, ∑ j, ‖W i j‖^2 ≤ p i^2) :
    ∑ i, Real.sqrt (eig Y i)*mass Y W i ≤ Real.sqrt d * ∑ i, p i := by
  let Z := half Y*W
  have hz : Zᴴ*Z = (d:𝕜) • (1 : Matrix I I 𝕜) := by
    unfold Z
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (half Y)ᴴ,half_sq,Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ,← conjTranspose_mul,hid]
  rw [half_trace,Matrix.trace,map_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let z := Z.submatrix (fun _ : Unit => i) id
  let w := W.submatrix (fun _ : Unit => i) id
  have he : ‖z‖ ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le
    rw [rowSquare,Fintype.sum_unique]
    exact row_cap _ hd hz _
  have hf : ‖w‖ ≤ p i := by
    apply le_of_sq_le_sq _ (hp _)
    rw [rowSquare,Fintype.sum_unique]
    exact hw _
  have hi := (rectBound z w).trans (mul_le_mul he hf (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [trace,Fintype.sum_unique] at hi
  exact hi

#print axioms half_bound
end
end GrowthChord
