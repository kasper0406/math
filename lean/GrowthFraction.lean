import GrowthLensMatching

/-! A capped fractional basis by finite augmentation. -/

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable (r : Finset τ → ℝ) (c : τ → ℝ)
    (hz : r ∅ = 0) (hn : ∀ s, 0 ≤ r s) (hc : ∀ t, 0 ≤ c t)
    (hs : ∀ s t, r (s ∪ t) + r (s ∩ t) ≤ r s + r t)

include hz hn hc hs in
theorem grow (z : Finset τ) :
    ∃ (x : τ → ℝ) (s : Finset τ), (∀ t, 0 ≤ x t ∧ x t ≤ c t) ∧
      (∀ a, ∑ i ∈ a, x i ≤ r a) ∧ (∑ i ∈ s, x i) = r s ∧
      ∀ i ∈ z, i ∉ s → x i = c i := by
  induction z using Finset.induction_on with
  | empty => exact ⟨0,∅,fun i => ⟨le_rfl,hc i⟩,fun a => by simpa using hn a,by simp [hz],by simp⟩
  | @insert j z _ ih =>
    obtain ⟨x,s,hx,hb,he,hu⟩ := ih
    let slack := fun a => r a - ∑ i ∈ a, x i
    obtain ⟨a,ha,hm⟩ := exists_min_image (univ.filter fun a : Finset τ => j ∈ a) slack
      ⟨{j},by simp⟩
    have hj := (mem_filter.mp ha).2
    let d := min (c j-x j) (slack a)
    have hd : 0 ≤ d := le_min (sub_nonneg.mpr (hx j).2) (sub_nonneg.mpr (hb _))
    let y := fun i => x i + if i=j then d else 0
    have hy (i) : 0 ≤ y i ∧ y i ≤ c i := by
      by_cases h : i = j
      · subst i
        simp only [y,ite_true]
        exact ⟨add_nonneg (hx j).1 hd,by linarith only [show d ≤ c j-x j from min_le_left _ _]⟩
      simpa [y,h] using hx i
    have hy' (t : Finset τ) : ∑ i ∈ t, y i = (∑ i ∈ t, x i)+(if j ∈ t then d else 0) := by
      simp [y,sum_add_distrib]
    have ht (t : Finset τ) : ∑ i ∈ t, y i ≤ r t := by
      rw [hy']
      split
      · next h =>
        have hl : d ≤ slack t := (min_le_right _ _).trans (hm t (by simp [h]))
        unfold slack at hl
        linarith
      · simpa using hb t
    have hv : ∑ i ∈ s, y i = r s := by
      apply le_antisymm (ht s)
      rw [hy',he]
      exact le_add_of_nonneg_right (by split <;> simp [hd])
    by_cases h : c j - x j ≤ slack a
    · refine ⟨y,s,hy,ht,hv,?_⟩
      intro i hi hne
      by_cases h' : i = j
      · subst i
        simp [y,d,min_eq_left h]
      simp [y,h',hu i ((mem_insert.mp hi).resolve_left h') hne]
    · have ha' : ∑ i ∈ a, y i = r a := by
        rw [hy',ite_eq_left hj,show d = slack a from min_eq_right (not_le.mp h).le]
        unfold slack
        ring
      refine ⟨y,s∪a,hy,ht,le_antisymm (ht _) ?_,?_⟩
      · linarith only [hs s a,show (∑ i ∈ s∪a, y i)+(∑ i ∈ s∩a, y i) = (∑ i ∈ s,y i)+(∑ i ∈ a,y i) from sum_union_inter,hv,ha',ht (s∩a)]
      · intro i hi hne
        have h' : i ≠ j := by rintro rfl; exact hne (mem_union_right _ hj)
        simp [y,h',hu i ((mem_insert.mp hi).resolve_left h') (fun hh => hne (mem_union_left _ hh))]

include hz hn hc hs in
theorem packing (h : ∀ s, r univ ≤ r s + ∑ i ∈ sᶜ, c i) :
    ∃ x : τ → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ c t) ∧
      (∀ a, ∑ i ∈ a, x i ≤ r a) ∧ (∑ t, x t) = r univ := by
  obtain ⟨x,s,hx,hb,he,hu⟩ := grow r c hz hn hc hs univ
  refine ⟨x,hx,hb,le_antisymm (hb _) ?_⟩
  rw [← sum_add_sum_compl s,he]
  exact (h s).trans_eq (congrArg (r s + ·) (sum_congr rfl fun i hi =>
    (hu i (mem_univ i) (mem_compl.mp hi)).symm))

#print axioms packing

end
end GrowthFraction
