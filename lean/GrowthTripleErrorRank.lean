import GrowthTriple

/-! Adjoin a universal label for an arbitrary residual tensor. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
local notation "M" => Matrix κ κ ℂ
local notation "V" => Matrix Unit κ ℂ
variable (u : τ → κ → ℂ)
omit [DecidableEq τ] in
theorem positive (x w : τ → ℝ) (H : M) (hH : Observable u x w H) :
    ∃ (U : M) (a : κ → ℝ), Orth U ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = ∑ t, w t*x t ∧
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
  refine ⟨U,hh.eigenvalues,hu,?_,?_,?_⟩
  · intro i
    let z : V := U.submatrix (fun _ => i) id
    have hz : Wire H z (hh.eigenvalues i) := by
      ext k j : 1
      have h' := congrArg (fun Z => Z i j) he
      simp only [diagonal_mul] at h'
      exact h'
    apply hH.nonneg _ _ hz
    intro h0
    have he' : ∀ j, U i j = 0 := fun j => congrArg (fun Z => Z () j) h0
    have h := hu.row i
    simp [he'] at h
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


def aug (S : Finset (Option τ)) : ℝ :=
  if none ∈ S then Fintype.card κ else dim u (S.preimage some (Option.some_injective τ).injOn)

omit [Fintype τ] [DecidableEq κ] in
theorem aug_rank : GrowthJoint.Three.Rank (aug u) := by
  classical
  have he (S : Finset (Option τ)) : dim u (S.preimage some (Option.some_injective τ).injOn) ≤
      (Fintype.card κ : ℝ) := GrowthSigned.top _ _
  have hm (S T : Finset (Option τ)) (h : S ⊆ T) :
      dim u (S.preimage some (Option.some_injective τ).injOn) ≤
      dim u (T.preimage some (Option.some_injective τ).injOn) := by
    apply Nat.cast_le.mpr
    exact Submodule.finrank_mono (Submodule.span_mono
      (Set.image_mono (by intro i hi; simpa using h (show some i ∈ S by simpa using hi))))
  constructor
  · simp [aug,GrowthSigned.empty]
  · intro S T h
    unfold aug
    split_ifs with hS hT hT
    · exact le_rfl
    · exact (hT (h hS)).elim
    · exact he _
    · exact hm _ _ h
  · intro S T
    simp only [aug,mem_union,mem_inter]
    by_cases h : none ∈ S
    · by_cases k : none ∈ T
      · simp [h,k]
      simp only [h,k,true_or,ite_true,true_and,ite_false]
      exact add_le_add le_rfl (hm _ _ inter_subset_right)
    by_cases k : none ∈ T
    · simp only [k,h,or_true,ite_true,false_and,ite_false]
      rw [add_comm]
      exact add_le_add (hm _ _ inter_subset_left) le_rfl
    have hu : (S∪T).preimage some (Option.some_injective τ).injOn =
        S.preimage some (Option.some_injective τ).injOn ∪
        T.preimage some (Option.some_injective τ).injOn := by ext; simp only [mem_preimage,mem_union]
    have hi : (S∩T).preimage some (Option.some_injective τ).injOn =
        S.preimage some (Option.some_injective τ).injOn ∩
        T.preimage some (Option.some_injective τ).injOn := by ext; simp only [mem_preimage,mem_inter]
    simp only [h,k,or_self,and_self,ite_false,hu,hi]
    exact submod _ _ _

#print axioms positive
#print axioms aug_rank
end
end GrowthTriple
