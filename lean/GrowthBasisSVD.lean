import Mathlib.Analysis.Matrix.Spectrum

/-! Any square complex matrix has two unitary bases in which all
off-diagonal entries vanish. Extend the normalized nonzero columns
after diagonalizing the Gram matrix. -/
namespace GrowthBasis
open Matrix
open scoped InnerProductSpace
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "E" => EuclideanSpace ℂ ι
local notation "U" => unitaryGroup ι ℂ

def Sparse (X : M) := ∀ i j, i ≠ j → X i j = 0

def vec (X : M) (j : ι) : E := WithLp.toLp 2 fun i => X i j

omit [DecidableEq ι] in
theorem inner_vec (X Y : M) (i j : ι) :
    ⟪vec X i, vec Y j⟫_ℂ = (Xᴴ * Y) i j := by
  simp only [vec,PiLp.inner_apply,RCLike.inner_apply,Matrix.mul_apply,conjTranspose_apply,
    starRingEnd_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem left_basis (X : M) (h : Sparse (Xᴴ * X)) :
    ∃ V : U, Sparse ((V.val)ᴴ * X) := by
  let s := {i | vec X i ≠ 0}
  let v (i) := ((‖vec X i‖:ℂ)⁻¹) • vec X i
  have ho : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨fun i => norm_smul_inv_norm (𝕜:=ℂ) i.property,?_⟩
    intro i j hij
    change ⟪v i.val,v j.val⟫_ℂ = 0
    unfold v
    rw [inner_smul_left, inner_smul_right,
      inner_vec,h i.val j.val (fun he => hij (Subtype.ext he)),mul_zero,mul_zero]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let V : M := of fun i j => b j i
  have hv (j) : vec V j = b j := rfl
  have hu : V ∈ U := by
    apply mem_unitaryGroup_iff'.mpr
    change Vᴴ * V = 1
    ext i j
    rw [← inner_vec,hv,hv,b.inner_eq_ite,Matrix.one_apply]
  refine ⟨⟨V,hu⟩,fun i j hij => ?_⟩
  change (Vᴴ * X) i j = 0
  rw [← inner_vec,hv]
  by_cases hj : vec X j = 0
  · rw [hj,inner_zero_right]
  have hz := b.inner_eq_zero hij
  rw [hb j hj] at hz
  unfold v at hz
  rw [inner_smul_right] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hj)))

theorem svd (X : M) : ∃ V W : U, Sparse (V.valᴴ * X * W.val) := by
  have h : (Xᴴ * X).IsHermitian := by rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose]
  let W := h.eigenvectorUnitary
  have hd : (X * W.val)ᴴ * (X * W.val) = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,← Matrix.mul_assoc]
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    exact he
  obtain ⟨V,hV⟩ := left_basis (X * W.val) (by
    rw [hd]; exact fun _ _ hij => diagonal_apply_ne _ hij)
  exact ⟨V,W,by rw [Matrix.mul_assoc]; exact hV⟩

#print axioms left_basis
#print axioms svd
end
end GrowthBasis
