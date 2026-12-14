import GrowthPackingDense

/-! A bounded left input that keeps one chosen branch and kills
all other members of an arbitrary small set of nodes. -/
namespace GrowthPacking
open Polynomial Finset
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {w d r i k h N : ℕ} {S T H D : Finset ℕ}

def minimal (𝕜 : Type*) [RCLike 𝕜] (w k i : ℕ) :=
  ∀ j ∈ targets w, ‖eval (k:𝕜) (cardPoly 𝕜 (targets w) i)‖ ≤
    ‖eval (k:𝕜) (cardPoly 𝕜 (targets w) j)‖

theorem probe (hm : minimal 𝕜 w k i) (hk : k ∈ H) (h0 : w < k)
    (hs : H ⊆ grid w d) (hc : H.card ≤ h) (hw : h ≤ w) :
    ∃ P : 𝕜[X], P.natDegree < w ∧
      eval (k:𝕜) P = eval (k:𝕜) (cardPoly 𝕜 (targets w) i) ∧
      (∀ j ∈ H, j ≠ k → eval (j:𝕜) P = 0) ∧
      ∀ j ∈ targets w, ‖eval (j:𝕜) P‖ ≤ overhead (w+d) h ^ 2 := by
  let A := targets w
  let E := H \ A
  have ha : A.card = w := by simp [A,targets]
  have he : k ∈ E := mem_sdiff.mpr ⟨hk,fun ht => h0.not_ge (mem_Ioc.mp ht).2⟩
  have ht : E.card ≤ (A \ H).card := by
    have h1 := card_sdiff_add_card_inter A H
    rw [inter_comm] at h1
    have h2 := card_sdiff_add_card_inter H A
    unfold E
    omega
  obtain ⟨T,hts,hct⟩ := exists_subset_card_eq ht
  have hta : T ⊆ A := hts.trans sdiff_subset
  let D := A \ T
  have hu : Disjoint E D := disjoint_left.mpr fun _ hj h' =>
    (mem_sdiff.mp hj).2 (mem_sdiff.mp h').1
  have hv : Disjoint T D := disjoint_left.mpr fun _ hj h' => (mem_sdiff.mp h').2 hj
  have hn : (E ∪ D).card = w := by
    rw [card_union_of_disjoint hu,← hct,add_comm,card_sdiff_add_card_eq_card hta,ha]
  have hj : H ⊆ E ∪ D := by
    intro l hl
    by_cases h' : l ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h',fun h => (mem_sdiff.mp (hts h)).2 hl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hl,h'⟩)
  refine ⟨C (eval (k:𝕜) (cardPoly 𝕜 A i)) * cardPoly 𝕜 (E ∪ D) k,?_,?_,?_,?_⟩
  · have := card_pos.mpr (show H.Nonempty from ⟨k,hk⟩)
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C,card_degree (hj hk),hn]
    omega
  · rw [eval_mul,eval_C,node (hj hk),mul_one]
  · intro j h1 h2
    rw [eval_mul,off h2.symm (hj h1),mul_zero]
  intro j hj'
  rw [eval_mul,eval_C,norm_mul]
  by_cases ht' : j ∈ T
  · have hb := cancel 𝕜 he ht' hu hv
    rw [show T ∪ D = A from union_sdiff_of_subset hta] at hb
    have hg (l) (hl : l ∈ E) : l ≤ w+d := by
      have := hs (mem_sdiff.mp hl).1
      simp only [grid,mem_range] at this
      omega
    have hf (l) (hl : l ∈ targets w) : l ≤ w+d :=
      (mem_Ioc.mp hl).2.trans (Nat.le_add_right _ _)
    have hE : E.card ≤ h := (card_le_card sdiff_subset).trans hc
    refine (mul_le_mul_of_nonneg_right (hm j hj') (norm_nonneg _)).trans ?_
    rw [mul_comm,hb,pow_two]
    exact mul_le_mul (small_basis 𝕜 he hE (hf j hj') hg)
      (small_basis 𝕜 ht' (hct.trans_le hE) (hg k he) (fun l hl => hf l (hta hl)))
      (norm_nonneg _) (overhead_nn _ _)
  have hh : j ∈ D := mem_sdiff.mpr ⟨hj',ht'⟩
  rw [off (ne_of_mem_of_not_mem he (disjoint_right.mp hu hh)) (mem_union_right E hh),
    norm_zero,mul_zero]
  exact sq_nonneg _

#print axioms probe
end
end GrowthPacking
