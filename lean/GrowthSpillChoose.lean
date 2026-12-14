import GrowthFrontClip

/-! Simultaneous selection in two linear matroids, with a span test
for orthogonally projected coefficient columns. -/
namespace GrowthSpill
open Matrix GrowthSpreadNext Finset

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}

/-- Greedy selection needs the extension condition only on smaller sets.
No finiteness of the ambient types is necessary. -/
theorem choose_independent (F G : τ → Matrix ι ι 𝕜) (hit : τ → Prop) (m : ℕ)
    (h : ∀ J : Finset τ, J.card < m → ∃ t, hit t ∧
      F t ∉ Submodule.span 𝕜 (F '' (J : Set τ)) ∧ G t ∉ Submodule.span 𝕜 (G '' (J : Set τ))) :
    ∃ J : Finset τ, J.card = m ∧ (∀ t ∈ J, hit t) ∧
      LinearIndependent 𝕜 (fun t : J => F t.val) ∧
      LinearIndependent 𝕜 (fun t : J => G t.val) := by
  classical
  induction m with
  | zero =>
    refine ⟨∅,card_empty,fun t ht => (notMem_empty t ht).elim,?_,?_⟩
    · change LinearIndepOn 𝕜 F (↑(∅ : Finset τ) : Set τ)
      rw [coe_empty]
      exact linearIndepOn_empty _ _
    · change LinearIndepOn 𝕜 G (↑(∅ : Finset τ) : Set τ)
      rw [coe_empty]
      exact linearIndepOn_empty _ _
  | succ m ih =>
    obtain ⟨J,hJ,hj,hF,hG⟩ := ih (fun J hj => h J (Nat.lt_succ_of_lt hj))
    obtain ⟨t,ht,hf,hg⟩ := h J (hJ ▸ Nat.lt_succ_self _)
    have hne : t ∉ J := fun hmem => hf (Submodule.subset_span (Set.mem_image_of_mem F hmem))
    refine ⟨insert t J,by rw [card_insert_of_notMem hne,hJ],?_,?_,?_⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact ht
      exact hj _ hs
    · change LinearIndepOn 𝕜 F (↑(insert t J) : Set τ)
      rw [coe_insert]
      exact LinearIndepOn.insert (show LinearIndepOn 𝕜 F (J : Set τ) from hF) hf
    · change LinearIndepOn 𝕜 G (↑(insert t J) : Set τ)
      rw [coe_insert]
      exact LinearIndepOn.insert (show LinearIndepOn 𝕜 G (J : Set τ) from hG) hg

/-- An operator annihilating the selected columns annihilates every
column in their linear span, whether or not it is a projection. -/
theorem applyP_span [Fintype ι] (P : Matrix (ι × ι) (ι × ι) 𝕜) (F : τ → Matrix ι ι 𝕜)
    (J : Finset τ) (h : ∀ t ∈ J, applyP P (F t) = 0)
    {t : τ} (ht : F t ∈ Submodule.span 𝕜 (F '' (J : Set τ))) :
    applyP P (F t) = 0 := by
  let L : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 :=
    { toFun := applyP P
      map_add' := by
        intro X Y
        ext i j
        simp only [applyP,of_apply,Matrix.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro z X
        ext i j
        simp only [applyP,of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm,mul_sum] }
  have hs : Submodule.span 𝕜 (F '' (J : Set τ)) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s,hs,rfl⟩
    exact h s hs
  exact hs ht

#print axioms choose_independent
#print axioms applyP_span
end GrowthSpill
