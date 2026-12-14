import GrowthSpillMany

/-! Residual lengths from Gram determinants for any finite coefficient tuple. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def cols (F : τ → M) (f : J → τ) : Matrix (ι × ι) J 𝕜 :=
  of fun x i => F (f i) x.1 x.2

def sqvol (F : τ → M) (f : J → τ) : ℝ := ‖((cols F f)ᴴ * cols F f).det‖

def away (F : τ → M) (f : J → τ) : U :=
  1 - cols F f * ((cols F f)ᴴ * cols F f)⁻¹ * (cols F f)ᴴ

omit [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem sqvol_comp {I : Type} (F : τ → M) (f : J → τ) (e : I → J) :
    (cols F (f ∘ e))ᴴ * cols F (f ∘ e) = ((cols F f)ᴴ * cols F f).submatrix e e := by
  ext i j : 1
  rfl

omit [DecidableEq ι] in
theorem sqvol_equiv {I : Type} [Fintype I] [DecidableEq I] (F : τ → M) (f : J → τ) (e : I ≃ J) :
    sqvol F (f ∘ e) = sqvol F f := by
  rw [sqvol,sqvol,sqvol_comp,det_submatrix_equiv_self]

omit [DecidableEq ι] in
theorem sqvol_inj {I : Type} [Fintype I] [DecidableEq I] (F : τ → M) (f : J → τ)
    (h : 0 < sqvol F f) (e : I → J) (he : Function.Injective e) :
    0 < sqvol F (f ∘ e) := by
  have hi : Function.Injective (cols F f).mulVec := by
    intro x y heq
    apply mulVec_injective_of_isUnit (A := (cols F f)ᴴ * cols F f)
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h)))
    rw [← mulVec_mulVec,← mulVec_mulVec,heq]
  have hp := PosDef.conjTranspose_mul_self _ hi
  rw [sqvol,sqvol_comp]
  exact norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp (hp.submatrix he).isUnit).ne_zero

theorem clean (F : τ → M) (f : J → τ) (h : 0 < sqvol F f) :
    Proj (away F f) ∧ RCLike.re (away F f).trace = n^2 - Fintype.card J ∧
    ∀ j, applyP (away F f) (F (f j)) = 0 := by
  let X := cols F f
  let G := Xᴴ * X
  have hi : IsUnit G.det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h)
  have he : Gᴴ = G := by simp [G]
  have hi' : X * G⁻¹ * Xᴴ * X = X := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    change X * (G⁻¹ * G) = X
    rw [nonsing_inv_mul _ hi,Matrix.mul_one]
  have hp : Proj (X * G⁻¹ * Xᴴ) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        conjTranspose_nonsing_inv,he,Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi']
  refine ⟨GrowthFront.compl _ hp,?_,?_⟩
  · change RCLike.re (1-X * G⁻¹ * Xᴴ).trace = _
    rw [trace_sub,trace_mul_comm,← Matrix.mul_assoc]
    change RCLike.re ((1:U).trace - (G*G⁻¹).trace) = _
    rw [mul_nonsing_inv _ hi,map_sub,trace_one,trace_one,RCLike.natCast_re,
        RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul,sq]
  · have hh : away F f * X = 0 := by
      change (1-X * G⁻¹ * Xᴴ)*X=0
      rw [Matrix.sub_mul,Matrix.one_mul,hi',sub_self]
    intro j
    ext a b : 1
    exact congrArg (fun Z => Z (a,b) j) hh

end
end GrowthVolume
