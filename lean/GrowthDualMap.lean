import GrowthDualTail

/-! Spectral projections commute with an intertwining map, with a matching
positive rescaling of the cutoff. The two matrices may have different sizes. -/
namespace GrowthDual
open Matrix Unitary GrowthSpectral
noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]

private theorem conjugate_test (U : Matrix.unitaryGroup ι ℝ)
    (V : Matrix.unitaryGroup τ ℝ) (E : Matrix ι τ ℝ) (a : ι → ℝ) (b : τ → ℝ) (c : ℝ) :
    (conjStarAlgAut ℝ _ U (diagonal a)) * E =
      c • (E * conjStarAlgAut ℝ _ V (diagonal b)) ↔
    diagonal a * (star U.val * E * V.val) =
      c • (star U.val * E * V.val * diagonal b) := by
  rw [conjStarAlgAut_apply,conjStarAlgAut_apply]
  have hu : U.val * star U.val = 1 := U.property.2
  have hv : V.val * star V.val = 1 := V.property.2
  have hu' : star U.val * U.val = 1 := U.property.1
  have hv' : star V.val * V.val = 1 := V.property.1
  constructor
  · intro h
    have e := congrArg (fun M => star U.val * M * V.val) h
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc
      (star U.val) U.val,hu',hv',Matrix.mul_one,Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc] using e
  · intro h
    have e := congrArg (fun M => U.val * M * star V.val) h
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc
      U.val (star U.val),hu,hv,Matrix.mul_one,Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc] using e

/-- An eigenvalue exactly at the cutoff belongs to the low subspace on both sides. -/
theorem low_intertwine {H : Matrix ι ι ℝ} {G : Matrix τ τ ℝ} (hh : H.PosSemidef)
    (hg : G.PosSemidef) (E : Matrix ι τ ℝ) (c s : ℝ) (hc : 0 < c)
    (h : H * E = c • (E * G)) :
    low hh (c*s) * E = E * low hg s := by
  let U := hh.isHermitian.eigenvectorUnitary
  let V := hg.isHermitian.eigenvectorUnitary
  let a := hh.isHermitian.eigenvalues
  let b := hg.isHermitian.eigenvalues
  have h' := (conjugate_test U V E a b c).mp (by
    have h1 : H = conjStarAlgAut ℝ _ U (diagonal a) := hh.isHermitian.spectral_theorem
    have h2 : G = conjStarAlgAut ℝ _ V (diagonal b) := hg.isHermitian.spectral_theorem
    rw [← h1,← h2]
    exact h)
  have he : high hh (c*s)*E = E * high hg s := by
    suffices h0 : conjStarAlgAut ℝ _ U (diagonal (fun i => if c*s < a i then 1 else 0)) * E =
        (1:ℝ) • (E * conjStarAlgAut ℝ _ V (diagonal (fun j => if s < b j then 1 else 0))) by
      rw [one_smul] at h0
      exact h0
    apply (conjugate_test U V E _ _ 1).mpr
    ext i j
    have hij := congrArg (fun M => M i j) h'
    simp only [diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,one_mul] at hij ⊢
    by_cases hz : (star U.val * E * V.val) i j = 0
    · simp [hz]
    have heq : a i = c * b j := by
      apply mul_right_cancel₀ hz
      rw [hij]
      ring
    simp [heq,mul_lt_mul_iff_right₀ hc,ite_mul,mul_ite]
  rw [low,low,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,he]

end
end GrowthDual
