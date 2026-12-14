import GrowthTripleErrorRank

/-! Shift every ready weight by the cost of the residual label.
Labels below that cost have no base mass. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
local notation "M" => Matrix κ κ ℂ
local notation "V" => Matrix Unit κ ℂ
variable (u : τ → κ → ℂ)


variable (x w : Option τ → ℝ) (hx : Ready (aug u) x w)
include hx

omit [DecidableEq κ] in
theorem aug_sum : ∑ i, x i = Fintype.card κ := by
  rw [hx.1.2.2]
  simp [aug]

omit [DecidableEq κ] in
theorem below (i : τ) (hi : w (some i) < w none) : x (some i) = 0 := by
  let S := levels w (w (some i))
  have hs : ∑ j ∈ S, x j = Fintype.card κ := by
    have hh : none ∈ S := (level _ _ _).mpr hi
    have he : ∑ j ∈ S, x j = aug u S := hx.2 _
    rw [he,aug,ite_eq_left hh]
  have he := sum_add_sum_compl S x
  rw [hs,aug_sum u x w hx] at he
  have hh : x (some i) ≤ ∑ j ∈ Sᶜ, x j :=
    single_le_sum (f:=x) (fun j _ => (hx.1.1 j).1)
      (mem_compl.mpr (fun h => (lt_irrefl _) ((level _ _ _).mp h)))
  linarith only [he,hh,(hx.1.1 (some i)).1]

omit [DecidableEq κ] in
theorem above (s : ℝ) (hs : 0 ≤ s) :
    let v := fun i => max (w (some i) - w none) 0
    ∑ i ∈ levels v s, x (some i) = dim u (levels v s) := by
  intro v
  let S := levels w (s+w none)
  have hn : none ∉ S := by
    rw [show S = _ from rfl,level]
    linarith
  have he (i) : some i ∈ S ↔ i ∈ levels v s := by
    unfold S
    rw [level,level]
    unfold v
    rw [lt_max_iff,lt_sub_iff_add_lt]
    exact ⟨Or.inl,fun h => h.resolve_right hs.not_gt⟩
  have ht : ∑ j ∈ S, x j = aug u S := hx.2 _
  rw [aug,ite_eq_right hn,show S.preimage some (Option.some_injective τ).injOn =
    levels v s from by ext i; rw [mem_preimage,he]] at ht
  have hh : (∑ j ∈ S, x j) = ∑ i ∈ levels v s, x (some i) := by
    have h1 : (∑ j ∈ S, x j) = ∑ j, if j ∈ S then x j else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [h1,Fintype.sum_option]
    simp only [ite_eq_right hn,zero_add,he,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact hh.symm.trans ht

theorem aug_adapted :
    ∃ (U : M) (a : κ → ℝ), Orth U ∧ (∑ i, a i) = ∑ t, w t*x t ∧
      (∀ i, w none ≤ a i) ∧ ∀ t i, (U *ᵥ u t) i ≠ 0 → w (some t) ≤ a i := by
  let v := fun i => max (w (some i)-w none) 0
  obtain ⟨H,hH⟩ := build u (fun i => x (some i)) v (fun _ => le_max_right _ _)
    (above u x w hx)
  obtain ⟨U,a,hU,hp,ht,hu⟩ := positive _ _ _ _ hH
  refine ⟨U,fun i => a i + w none,hU,?_,fun i => le_add_of_nonneg_left (hp i),?_⟩
  · have hh (i) : v i * x (some i) = (w (some i)-w none) * x (some i) := by
      by_cases hi : w (some i) < w none
      · rw [below u x w hx i hi,mul_zero,mul_zero]
      rw [show v i = _ from max_eq_left (sub_nonneg.mpr (le_of_not_gt hi))]
    have hs := aug_sum u x w hx
    rw [Fintype.sum_option] at hs
    rw [sum_add_distrib,ht,sum_const,card_univ,nsmul_eq_mul,Fintype.sum_option]
    simp only [hh,sub_mul,sum_sub_distrib,← mul_sum]
    rw [← hs]
    ring
  intro t i h
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans (hu t i h))

#print axioms aug_adapted
end
end GrowthTriple
