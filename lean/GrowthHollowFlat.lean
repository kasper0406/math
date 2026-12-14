import GrowthDecompose
import GrowthAlignment

/-! Flat orthogonal or unitary matrices in dyadic dimensions.
Only the equality of entry magnitudes is used in the hollowization. -/
namespace GrowthHollow
open Matrix GrowthExact GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ]


def Flat (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ (H : Matrix ι ι 𝕜) (c : 𝕜), H * Hᴴ = 1 ∧ ∀ i j, H i j * star (H i j) = c

theorem Flat.reindex (h : Flat 𝕜 ι) (e : τ ≃ ι) : Flat 𝕜 τ := by
  obtain ⟨H,c,he,hc⟩ := h
  refine ⟨H.submatrix e e,c,?_,fun i j => hc _ _⟩
  rw [conjTranspose_submatrix,submatrix_mul_equiv,he,submatrix_one_equiv]

theorem Flat.prod (h : Flat 𝕜 ι) (g : Flat 𝕜 τ) : Flat 𝕜 (ι × τ) := by
  obtain ⟨H,c,he,hc⟩ := h
  obtain ⟨G,d,ge,gc⟩ := g
  refine ⟨H ⊗ₖ G, c*d,?_,?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,he,ge,one_kronecker_one]
  · rintro ⟨i,k⟩ ⟨j,l⟩
    change H i j * G k l * star (H i j * G k l) = _
    rw [star_mul,← hc i j,← gc k l]
    ring

theorem pair : Flat 𝕜 Bool := by
  let x : 𝕜 := ↑((Real.sqrt 2)⁻¹)
  have hx : star x = x := by simp [x,RCLike.star_def]
  have he : x*x+x*x=1 := by
    unfold x
    rw [← RCLike.ofReal_mul,← RCLike.ofReal_add]
    have hu : (Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹ = 1 := by
      rw [← mul_inv,← sq,Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hu,RCLike.ofReal_one]
  let H : Matrix Bool Bool 𝕜 := Matrix.of fun i j => if i && j then -x else x
  refine ⟨H,x*x,?_,?_⟩
  · ext i j : 1
    have hx' : starRingEnd 𝕜 x = x := hx
    cases i <;> cases j <;>
      simp [Matrix.mul_apply,conjTranspose_apply,H,hx,hx',← two_mul] <;> convert he using 1 <;> ring
  · intro i j
    cases i <;> cases j <;> simp [H,hx]

theorem dyadic (n : ℕ) (hn : Fintype.card ι = 2^n) : Flat 𝕜 ι := by
  suffices hh : ∀ m : ℕ, Flat 𝕜 (Fin (2^m)) from
    (hh n).reindex (Fintype.equivOfCardEq (by simpa using hn))
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    exact ⟨1,1,by simp,fun i j => by rw [Subsingleton.elim i j]; simp⟩
  | succ m ih =>
    exact (ih.prod pair).reindex (Fintype.equivOfCardEq (by simp [pow_succ]))

end
end GrowthHollow
