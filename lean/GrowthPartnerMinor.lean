import GrowthPartnerCost

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype τ]

omit [DecidableEq J] in
theorem rows (A : Matrix J τ 𝕜) :
    ∃ r : Fin A.rank → J, Function.Injective r ∧ LinearIndependent 𝕜 (A.row ∘ r) := by
  classical
  obtain ⟨κ,r,hr,hs,hi⟩ := exists_linearIndependent' 𝕜 A.row
  let _ : Fintype κ := Fintype.ofInjective r hr
  have he : A.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_row,← hs,linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank]
  let e := (Fintype.equivFinOfCardEq he.symm).symm
  exact ⟨_,hr.comp e.injective,hi.comp e e.injective⟩

omit [DecidableEq J] in
theorem minor (A : Matrix J τ 𝕜) :
    ∃ (r : Fin A.rank → J) (c : Fin A.rank → τ),
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨r,hr,hi⟩ := rows A
  let B := A.submatrix r id
  have hl : LinearIndependent 𝕜 B.row := hi
  have h : Bᵀ.rank = A.rank := by rw [rank_transpose,hl.rank_matrix,Fintype.card_fin]
  obtain ⟨c,hc,hu⟩ := (show ∃ c : Fin A.rank → τ, Function.Injective c ∧
      LinearIndependent 𝕜 (Bᵀ.row ∘ c) by have e := rows Bᵀ; rw [h] at e; exact e)
  have he : LinearIndependent 𝕜 (A.submatrix r c).col := hu
  exact ⟨r,c,hr,hc,((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp he)).ne_zero⟩

theorem expand (X : Matrix J τ 𝕜) (Y : Matrix τ J 𝕜) :
    (X*Y).det = ∑ p : J → τ, (X.submatrix id p).det * ∏ i, Y (p i) i := by
  classical
  simp only [det_apply',Matrix.mul_apply,prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ,
    submatrix_apply,id_eq,Finset.sum_mul,prod_mul_distrib,mul_assoc]
  rw [sum_comm]

theorem pick (X : Matrix J τ 𝕜) (Y : Matrix τ J 𝕜) (h : (X*Y).det ≠ 0) :
    ∃ p : J → τ, Function.Injective p ∧ (X.submatrix id p).det ≠ 0 ∧ ∀ i, Y (p i) i ≠ 0 := by
  classical
  rw [expand] at h
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨he,hf⟩ := mul_ne_zero_iff.mp hp
  have hc := (linearIndependent_cols_of_det_ne_zero he).injective
  exact ⟨p,fun i j hij => hc (show X.col (p i) = X.col (p j) by rw [hij]),he,
    fun i => (Finset.prod_ne_zero_iff.mp hf) _ (mem_univ i)⟩

#print axioms minor
#print axioms pick

end
end GrowthPartner
