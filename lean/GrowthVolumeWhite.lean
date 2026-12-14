import GrowthVolumeLaw

/-! Whiten the weighted columns and restore determinant modulus one. -/
namespace GrowthVolumeLaw
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (A : τ → Matrix ι ι ℂ) (w : τ → ℝ)

def length (L : U) (t : τ) : ℝ := ‖L * column (flat A t)‖

theorem whiten (hw : ∀ t, 0 ≤ w t) (hd : 0 < vol A w) :
    ∃ Q : U, ‖Q.det‖^2 * vol A w = 1 ∧ ∑ t, w t * length A Q t ^ 2 = n^2 := by
  let G := gram A w
  let X := GrowthFrame.X w A
  let Q := CFC.sqrt (G⁻¹)
  have he : IsUnit G.det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hd)
  have hQ : Qᴴ = Q := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G⁻¹))).isHermitian
  have hh : Q*Q = G⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).inv.nonneg
  have hd' := congrArg (fun m => ‖Matrix.det m‖)
    (show Q*Q*G = 1 by rw [hh,nonsing_inv_mul G he])
  simp only [det_mul,norm_mul,det_one,norm_one] at hd'
  refine ⟨Q,by rw [sq]; exact hd',?_⟩
  have hm : (Q*X)*(Q*X)ᴴ = 1 := by
    rw [conjTranspose_mul,hQ,← Matrix.mul_assoc,Matrix.mul_assoc Q X]
    change Q * G * Q = _
    have hi : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by
      intro hz
      simp [hz] at hd')
    have hz : Q * G * Q * Q = Q := by
      rw [Matrix.mul_assoc,hh,Matrix.mul_assoc,mul_nonsing_inv G he,Matrix.mul_one]
    rw [← Matrix.mul_one (Q*G*Q),← mul_nonsing_inv Q hi,← Matrix.mul_assoc,hz,
      mul_nonsing_inv Q hi]
  have hc (t : τ) (i : I) : (Q*X) i t =
      (√(w t) : ℂ) * (Q *ᵥ flat A t) i := by
    simp only [Matrix.mul_apply,X,GrowthFrame.X,Matrix.of_apply,mulVec,dotProduct,
      flat,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_left_comm]; rfl
  have hs (i : I) : ∑ t, ‖(Q*X) i t‖^2 = 1 := by
    rw [← GrowthChord.diag_row,hm,one_apply_eq,RCLike.one_re]
  calc
    _ = ∑ t, ∑ i, ‖(Q*X) i t‖^2 := by
      refine sum_congr rfl fun t _ => ?_
      rw [length,col_norm,sq_sqrt (by positivity)]
      simp only [hc,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
        sq_sqrt (hw t),mul_sum]
    _ = _ := by rw [sum_comm]; simp_rw [hs]; simp [sq]

#print axioms whiten

end
end GrowthVolumeLaw
