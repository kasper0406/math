import GrowthFilterLaw
import GrowthTripleTarget
import Mathlib.Analysis.Matrix.Order

/-! Midpoint interpolation of determinant-normalized filters on a coefficient space. -/
namespace GrowthFilter
open Matrix GrowthFrame GrowthTriple Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix κ κ ℂ
local notation "X" => Matrix κ Unit ℂ

omit [DecidableEq κ] in
theorem length (A : M) (z : X) :
    ‖A*z‖^2 = RCLike.re ((Aᴴ*A*z) * zᴴ).trace := by
  have he := congrArg RCLike.re (rect_trace (A*z))
  rw [conjTranspose_mul,trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_assoc zᴴ Aᴴ A,Matrix.mul_assoc zᴴ,trace_mul_comm,RCLike.ofReal_re] at he
  exact he.symm

theorem root (P : M) (hp : ‖P.det‖ = 1) :
    ∃ B : M, Bᴴ=B ∧ 0 ≤ B ∧ B*B=Pᴴ*P ∧ ‖B.det‖=1 := by
  let B := CFC.sqrt (Pᴴ*P)
  have hn : 0 ≤ B := CFC.sqrt_nonneg _
  have he : B*B = Pᴴ*P := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self P).nonneg
  refine ⟨B,(nonneg_iff_posSemidef.mp hn).isHermitian,hn,he,?_⟩
  have hh := congrArg (fun m => ‖Matrix.det m‖) he
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,hp,one_mul] at hh
  nlinarith only [hh,norm_nonneg B.det]

theorem half (P : M) (hp : ‖P.det‖ = 1) :
    ∃ D : M, ‖D.det‖ = 1 ∧ ∀ z : X, ‖D*z‖^2 ≤ ‖z‖ * ‖P*z‖ := by
  obtain ⟨B,ha,hb,he,hd⟩ := root P hp
  let D := CFC.sqrt B
  have ht : Dᴴ = D := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hi : D*D = B := CFC.sqrt_mul_sqrt_self B hb
  refine ⟨D,?_,fun z => ?_⟩
  · have hh := congrArg (fun m => ‖Matrix.det m‖) hi
    simp only [det_mul,norm_mul,hd] at hh
    nlinarith only [hh,norm_nonneg D.det]
  · have hu : ‖B*z‖ = ‖P*z‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [length,length,ha,he]
    rw [length,ht,hi,mul_comm,← hu]
    exact GrowthSpread.pairing _ _

theorem middle (A B : M) (ha : ‖A.det‖ = 1) (hb : ‖B.det‖ = 1) :
    ∃ D : M, ‖D.det‖ = 1 ∧ ∀ z : X, ‖D*z‖^2 ≤ ‖A*z‖ * ‖B*z‖ := by
  have hi : IsUnit A.det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [ha];norm_num))
  have hm : (B*A⁻¹)*A = B := by rw [Matrix.mul_assoc,nonsing_inv_mul A hi,Matrix.mul_one]
  have hp := congrArg (fun m => ‖Matrix.det m‖) hm
  rw [det_mul,norm_mul,ha,hb,mul_one] at hp
  obtain ⟨D,hd,hu⟩ := half (B*A⁻¹) hp
  refine ⟨D*A,by rw [det_mul,norm_mul,ha,hd,one_mul],fun z => ?_⟩
  rw [Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc (B*A⁻¹),hm] using hu (A*z)

#print axioms middle

end
end GrowthFilter
