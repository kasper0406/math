import GrowthTripleFlag

/-! Spectral coordinates adapted to the full family of strict
superlevel sets, including arbitrary real, tied and negative weights. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
local notation "M" => Matrix κ κ ℂ
local notation "V" => Matrix Unit κ ℂ
variable (u : τ → κ → ℂ)

def Orth (U : M) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

omit [DecidableEq τ] in
theorem diagonalize (x w : τ → ℝ) (H : M) (hH : Observable u x w H) :
    ∃ (U : M) (a : κ → ℝ), Orth U ∧ (∑ i, a i) = ∑ t, w t*x t ∧
      ∀ t i, (U *ᵥ u t) i ≠ 0 → w t ≤ a i := by
  have hh : H.IsHermitian := hH.hermitian
  let U : M := (hh.eigenvectorUnitary : M)ᴴ
  have hu : Orth U := by
    unfold Orth U
    rw [conjTranspose_conjTranspose]
    exact ⟨hh.eigenvectorUnitary.property.2,hh.eigenvectorUnitary.property.1⟩
  have he : U * H = diagonal (fun i => (hh.eigenvalues i : ℂ)) * U := by
    have hg : U * H * Uᴴ = diagonal (fun i => (hh.eigenvalues i : ℂ)) := by
      unfold U
      rw [conjTranspose_conjTranspose]
      have h := hh.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at h
      exact h
    rw [← hg,Matrix.mul_assoc (U*H),hu.1,Matrix.mul_one]
  refine ⟨U,hh.eigenvalues,hu,?_,?_⟩
  · have h := hH.charge
    rw [hh.trace_eq_sum_eigenvalues] at h
    simpa only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_sum,Complex.ofReal_re] using h
  intro t i h
  let z : V := U.submatrix (fun _ => i) id
  have hz : Wire H z (hh.eigenvalues i) := by
    ext k j : 1
    have h' := congrArg (fun Z => Z i j) he
    simp only [diagonal_mul] at h'
    exact h'
  apply hH.detected z _ hz t
  intro he'
  exact h (congrArg (fun Z => Z () ()) he')

omit [DecidableEq τ] in
theorem adapted (x w : τ → ℝ) (h : Ready (dim u) x w)
    (hu : dim u univ = (Fintype.card κ : ℝ)) :
    ∃ (U : M) (a : κ → ℝ), Orth U ∧ (∑ i, a i) = ∑ t, w t*x t ∧
      ∀ t i, (U *ᵥ u t) i ≠ 0 → w t ≤ a i := by
  let b := ∑ t, |w t|
  let v := fun t => w t+b
  have hn (t) : 0 ≤ v t := by
    have he : |w t| ≤ b := single_le_sum (f:=fun i => |w i|) (fun _ _ => abs_nonneg _) (mem_univ t)
    unfold v
    linarith only [he,neg_le_abs (w t)]
  have he (s : ℝ) (_ : 0 ≤ s) : ∑ t ∈ levels v s, x t = dim u (levels v s) := by
    have hh : levels v s = levels w (s-b) := by
      ext t
      rw [level,level]
      exact (sub_lt_iff_lt_add).symm
    rw [hh]
    exact h.2 _
  obtain ⟨H,hH⟩ := build u x v hn he
  obtain ⟨U,a,hU,hs,hh⟩ := diagonalize u x v H hH
  refine ⟨U,fun i => a i-b,hU,?_,?_⟩
  · simp only [v,add_mul,sum_add_distrib,← mul_sum,h.1.2.2,hu] at hs
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hs]
    ring
  · intro t i hi
    exact le_sub_iff_add_le.mpr (hh _ _ hi)

#print axioms adapted
end
end GrowthTriple
