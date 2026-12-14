import SmithWitnessField

/-! The standard products form a basis, yielding an exact
field-independent rank for the constraints. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {N : L → ℕ} {f w : ∀ l, A l → ℕ}

abbrev Tableaux (N : L → ℕ) (f w : ∀ l, A l → ℕ) :=
  {x : Grid N A // ∀ l, Standard (f l) (w l) (x l)}

variable (K : Type) [Field K]

theorem joint_independent (hf : ∀ l, Function.Injective (f l)) :
    LinearIndependent K (fun x : Tableaux N f w => standardProduct K x.1) := by
  classical
  choose r hi ho using fun l => refine_order (key (n := N l) (f l))
  refine Fintype.linearIndependent_iff.mpr fun g hg z => ?_
  by_contra hz
  obtain ⟨x,hx,hmin⟩ := exists_min_image (univ.filter (fun x => g x ≠ 0))
    (fun x => sumRank r x.1) ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have he := congrFun hg x.1
  rw [Finset.sum_apply,sum_eq_single x] at he
  · exact (mem_filter.mp hx).2 (by simpa [prod_unit] using he)
  · intro y _ hne
    by_cases h : g y = 0
    · simp [h]
    have hn : standardProduct K y.1 x.1 = 0 := by
      by_contra hn
      exact (prod_strict hf ho y.2 hn (fun e => hne (Subtype.ext e.symm))).not_ge
        (hmin y (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp [hn]
  · simp

theorem constraint_rank (n : ℕ) (a : L → ℕ) (hf : ∀ l, Function.Injective (f l)) :
    Module.finrank K (rowSpace K n a f w) + Nat.card (Tableaux (fun l => n+a l) f w) =
      Fintype.card (Extended n a A) := by
  classical
  let T := Tableaux (fun l => n+a l) f w
  let H := fun x : T => standardProduct K x.1
  have he : (rowSpace K n a f w).dualCoannihilator = Submodule.span K (Set.range H) := by
    ext F
    rw [annihilator,joint_span hf]
    have hset : {R | ∃ x : Extended n a A, (∀ l, Standard (f l) (w l) (x l)) ∧
        R = standardProduct K x} = Set.range H := by
      ext R
      exact ⟨fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he.symm⟩,fun ⟨x,he⟩ => ⟨x.1,x.2,he.symm⟩⟩
    rw [hset]
  have hi : LinearIndependent K H := joint_independent K hf
  have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq (rowSpace K n a f w)
  rw [he,finrank_span_eq_card hi,Module.finrank_pi] at hr
  rw [Nat.card_eq_fintype_card]
  exact hr

#print axioms joint_independent
#print axioms constraint_rank
end
end SmithMixed.Flag.Joint.Highest
