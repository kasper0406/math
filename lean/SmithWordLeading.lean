import SmithWordRigid

/-! Independent permutations of equal-content blocks produce leading words
when the block label is the difference of batch and row indices. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset
noncomputable section

variable {D A C J Y : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype J] {n : ℕ} {G : Subgroup (Slots n)} {x : Word n D}

omit [DecidableEq A] in
theorem Initial.leading {u : A → D} {f : D → ℝ} {col : A → C}
    (h : Initial u f col) (hf : Function.Injective f)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (e : A ↪ Fin n)
    (he : ∀ a, x (e a) = u a)
    (hg : ∀ a b, col a = col b → Equiv.swap (e a) (e b) ∈ G)
    (R : J → Equiv.Perm A)
    (ht : ∀ i a, w (col (R i a)) - f (u (R i a)) = w (col a) - f (u a))
    (hi : ∀ i j, (∀ a, u (R i a) = u (R j a)) → i = j) :
    ∃ τ : Fin (Fintype.card J) → Slots n, LeadingWords G x τ := by
  let T (i : J) := (R i).viaFintypeEmbedding e
  let p := (Fintype.equivFin J).symm
  refine ⟨fun i => T (p i),fun i j => ?_⟩
  let y := shift (T (p i) * (T (p j))⁻¹) x
  by_cases hij : i = j
  · subst j
    exact .inl ⟨le_rfl,1,G.one_mem,by simp⟩
  have hc : ∃ a b, col a = col b ∧ y (e a) = y (e b) ∧ a ≠ b := by
    by_contra! hne
    let π := R (p i) * (R (p j))⁻¹
    have hh (a : A) : y (e a) = u (π a) := by
      have hR : (T (p j))⁻¹ (e a) = e ((R (p j))⁻¹ a) := by
        apply (T (p j)).injective
        simp [T]
      change x ((T (p i)) ((T (p j))⁻¹ (e a))) = _
      rw [hR]
      simp [T,π,he]
    have hπ (a : A) : w (col (π a)) - f (u (π a)) = w (col a) - f (u a) := by
      rw [show π a = R (p i) ((R (p j))⁻¹ a) from rfl,ht]
      simpa using (ht (p j) ((R (p j))⁻¹ a)).symm
    have hv := h.rigid hf w hw π hπ (fun a b hc he =>
      hne a b hc (by rw [hh,hh,he]))
    exact hij (p.injective (hi _ _ (fun a => by simpa [π] using hv (R (p j) a))))
  obtain ⟨a,b,hcol,heq,hn⟩ := hc
  refine .inr ⟨Equiv.swap (e a) (e b),hg _ _ hcol,
    Equiv.Perm.sign_swap (e.injective.ne hn),by simp,?_⟩
  exact funext (Equiv.apply_swap_eq_self heq)

variable [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] {k : ℕ}

def rowMove (v : Y → D) (y : Fin k → Anagrams v) : Equiv.Perm (Fin k × Y) where
  toFun a := (a.1,reorder v (y a.1) a.2)
  invFun a := (a.1,(reorder v (y a.1)).symm a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem Initial.blocks {u : A → D} {f : D → ℝ} {col : A → C}
    (h : Initial u f col) (hf : Function.Injective f)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (e : A ↪ Fin n)
    (he : ∀ a, x (e a) = u a)
    (hg : ∀ a b, col a = col b → Equiv.swap (e a) (e b) ∈ G)
    (v : Y → D) (a : Fin k × Y ↪ A)
    (ha : ∀ i j, u (a (i,j)) = v j)
    (hb : ∀ i j, w (col (a (i,j))) - f (u (a (i,j))) = (i.val : ℝ)) :
    ∃ τ : Fin ((Fintype.card (Anagrams v))^k) → Slots n, LeadingWords G x τ := by
  let R (y : Fin k → Anagrams v) := (rowMove v y).viaFintypeEmbedding a
  rw [← Fintype.card_fin k,← Fintype.card_fun]
  refine h.leading hf w hw e he hg R ?_ ?_
  · intro y b
    by_cases hmem : b ∈ Set.range a
    · obtain ⟨⟨i,j⟩,rfl⟩ := hmem
      simp only [R,Equiv.Perm.viaFintypeEmbedding_apply_image,rowMove,
        Equiv.coe_fn_mk,hb]
    · rw [show R y b = b from Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hmem]
  · intro y z heq
    funext i
    apply Subtype.ext
    funext j
    simpa only [R,Equiv.Perm.viaFintypeEmbedding_apply_image,rowMove,
      Equiv.coe_fn_mk,ha,reordered] using heq (a (i,j))

#print axioms Initial.leading
#print axioms Initial.blocks
end
end SmithMixed.Flag.Joint.BlockWord
