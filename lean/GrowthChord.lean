import GrowthSpreadNextFrame

/-! Simultaneous eigenvalue moments for a product frame and an exact right factor. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I K τ : Type*}
  [Fintype I] [Fintype K] [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
theorem ps (Y : Matrix K τ 𝕜) : (Yᴴ*Y).PosSemidef := posSemidef_conjTranspose_mul_self _
def eig (Y : Matrix K τ 𝕜) (t : τ) : ℝ := (ps Y).isHermitian.eigenvalues t
def basis (Y : Matrix K τ 𝕜) : Matrix τ τ 𝕜 := (ps Y).isHermitian.eigenvectorUnitary

theorem eig_nn (Y : Matrix K τ 𝕜) (t : τ) : 0 ≤ eig Y t := (ps Y).eigenvalues_nonneg _

theorem unitary (Y : Matrix K τ 𝕜) : basis Y * (basis Y)ᴴ = 1 :=
  (ps Y).isHermitian.eigenvectorUnitary.property.2

theorem spectrum (Y : Matrix K τ 𝕜) :
    (Y * basis Y)ᴴ * (Y * basis Y) = diagonal (fun t => (↑(eig Y t) : 𝕜)) := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,← Matrix.mul_assoc]
  have he := (ps Y).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  exact he

omit [DecidableEq τ] [Fintype τ] in
theorem diag_row (M : Matrix τ I 𝕜) (t : τ) :
    RCLike.re ((M*Mᴴ) t t) = ∑ i, ‖M t i‖^2 := by
  simp only [Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,RCLike.mul_conj,
    ← RCLike.ofReal_pow,map_sum,RCLike.ofReal_re]

variable (Y : Matrix K τ 𝕜) (W : Matrix τ I 𝕜)

def mass (t : τ) : ℝ := ∑ i, ‖((basis Y)ᴴ * W) t i‖^2

theorem mass_nn (t : τ) : 0 ≤ mass Y W t := sum_nonneg fun _ _ => sq_nonneg _

theorem change_basis : ‖(basis Y)ᴴ * W‖^2 = ‖W‖^2 := by
  have he := congrArg RCLike.re (rect_trace ((basis Y)ᴴ * W))
  rw [RCLike.ofReal_re,trace_mul_comm,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (basis Y),unitary,Matrix.one_mul,
    trace_mul_comm,rect_trace,RCLike.ofReal_re] at he
  exact he.symm

theorem mass_sum : (∑ t, mass Y W t) = ‖W‖^2 := by
  rw [← change_basis Y W,rowSquare]
  rfl

omit [Fintype I] in
theorem transformed : (Y*basis Y)ᴴ * (Y*W) =
    diagonal (fun t => (↑(eig Y t) : 𝕜)) * ((basis Y)ᴴ * W) := by
  rw [← spectrum,Matrix.mul_assoc _ (Y*basis Y),Matrix.mul_assoc,
    ← Matrix.mul_assoc (basis Y),unitary,Matrix.one_mul]

theorem square_sum : (∑ t, eig Y t^2 * mass Y W t) = ‖Yᴴ*(Y*W)‖^2 := by
  rw [← change_basis Y (Yᴴ*(Y*W)),← Matrix.mul_assoc,← conjTranspose_mul,transformed,rowSquare]
  simp only [mass,diagonal_mul,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,mul_sum]

variable [DecidableEq I] {n : ℝ} (hid : (Y*W)ᴴ*(Y*W) = (n:𝕜) • (1 : Matrix I I 𝕜))

include hid in
theorem first_sum : (∑ t, eig Y t * mass Y W t) = n*Fintype.card I := by
  have hi := congrArg (fun M => RCLike.re (Matrix.trace M)) hid
  change RCLike.re ((Y*W)ᴴ * (Y*W)).trace = _ at hi
  rw [trace_smul,trace_one,smul_eq_mul,RCLike.re_ofReal_mul,RCLike.natCast_re] at hi
  refine Eq.trans ?_ hi
  have he : Y * W = (Y*basis Y) * ((basis Y)ᴴ * W) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (basis Y),unitary,Matrix.one_mul]
  have hm := congrArg Matrix.conjTranspose he
  rw [hm,conjTranspose_mul,Matrix.mul_assoc,transformed,trace_mul_comm,Matrix.mul_assoc]
  simp only [trace,diag_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [diagonal_mul,RCLike.re_ofReal_mul,diag_row]
  rfl

include hid in
theorem leverage (hn : 0 ≤ n) (t : τ) : eig Y t * mass Y W t ≤ n := by
  let V := (Y * basis Y)ᴴ
  let U := V.submatrix (fun _ : Unit => t) id
  have he : ‖U‖^2 = eig Y t := by
    rw [rowSquare,Fintype.sum_unique]
    change (∑ j, ‖V t j‖^2) = _
    rw [← diag_row]
    unfold V
    rw [conjTranspose_conjTranspose,spectrum,diagonal_apply_eq,RCLike.ofReal_re]
  have hw : ‖U*(Y*W)‖^2 = eig Y t^2 * mass Y W t := by
    rw [show U*(Y*W) = (V*(Y*W)).submatrix (fun _ : Unit => t) id by ext; rfl,
      rowSquare,Fintype.sum_unique]
    unfold V
    rw [transformed]
    simp only [mass,submatrix_apply,id_eq,diagonal_mul,norm_mul,mul_pow,
      RCLike.norm_ofReal,sq_abs,mul_sum]
  have hc : Cap n (Y*W)ᴴ := by
    unfold Cap
    rw [conjTranspose_conjTranspose,hid,sub_self]
    exact PosSemidef.zero
  have h := leftAction hn hc Uᴴ
  rw [← conjTranspose_mul,frobenius_norm_conjTranspose,frobenius_norm_conjTranspose,
    hw,he] at h
  rcases (eig_nn Y t).eq_or_lt with hzero | hp
  · rw [← hzero,zero_mul]; exact hn
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

#print axioms leverage
#print axioms first_sum
#print axioms square_sum
end
end GrowthChord
