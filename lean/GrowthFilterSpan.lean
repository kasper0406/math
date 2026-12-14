import GrowthFilterNear

/-! Express a list span in orthonormal coordinates. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (X : Matrix (ι × ι) (ι × ι) ℂ) (hX : Orth X) (J : Finset (ι × ι)) (s : ℝ)

theorem coordinates (A : τ → Matrix ι ι ℂ) (S : Finset τ) :
    ∃ (Y : U) (K : Finset I), Orth Y ∧ (K.card : ℝ) = GrowthFraction.dim (flat A) S ∧
      ∀ t ∈ S, outside Y K (flat A t) = 0 := by
  classical
  obtain ⟨P,hP,hi,ht,hp,_⟩ := projector (flat A) S
  have hh : P.IsHermitian := hP
  let Y : U := (hh.eigenvectorUnitary : U)ᴴ
  have hy : Orth Y := by
    unfold Orth Y
    rw [conjTranspose_conjTranspose]
    exact ⟨hh.eigenvectorUnitary.property.2,hh.eigenvectorUnitary.property.1⟩
  let l := hh.eigenvalues
  let D := diagonal (fun i => (l i : ℂ))
  have hg : Y * P * Yᴴ = D := by
    unfold Y
    rw [conjTranspose_conjTranspose]
    have h := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have he : Y * P = D * Y := by
    rw [← hg,Matrix.mul_assoc (Y*P),hy.1,Matrix.mul_one]
  have hid : D * D = D := by
    rw [← hg,← Matrix.mul_assoc,Matrix.mul_assoc (Y*P) Yᴴ,
      ← Matrix.mul_assoc Yᴴ Y,hy.1,Matrix.one_mul,Matrix.mul_assoc Y P P,hi]
  let K := univ.filter (fun i => l i = 1)
  have hc (i) (h : i ∉ K) : l i = 0 := by
    have hu := congrArg (fun M => M i i) hid
    simp only [D,diagonal_mul,diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_inj] at hu
    have hf : l i ≠ 1 := by simpa [K] using h
    exact (mul_eq_zero.mp (show l i * (l i - 1) = 0 by rw [mul_sub,hu,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr hf)
  refine ⟨Y,K,hy,?_,fun t h => ?_⟩
  · rw [hh.trace_eq_sum_eigenvalues] at ht
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_sum,Complex.ofReal_re] at ht
    rw [← ht,← sum_subset (subset_univ K) (fun i _ h => hc i h)]
    exact (show (K.card:ℝ) = ∑ _i ∈ K, (1:ℝ) by simp).trans
      (sum_congr rfl fun i h => (mem_filter.mp h).2.symm)
  refine sum_eq_zero fun i h' => ?_
  have hq := congrFun (congrArg (fun Q => Q *ᵥ flat A t) he) i
  simp only [← mulVec_mulVec,hp t h,D,mulVec_diagonal,hc i (mem_compl.mp h'),
    Complex.ofReal_zero,zero_mul] at hq
  simp [hq]

#print axioms coordinates

end
end GrowthFilter
