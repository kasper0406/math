import SmithWitnessRows

/-! Exact equivalence with unit-shear invariance and a spanning theorem
for the space of joint solutions. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n : ℕ} {f w : D → ℕ} {F : Word n D → K}

theorem Relations.fixed (h : Relations f w F) : Fixed f w F := by
  classical
  refine ⟨h.content,fun i j hij x => ?_⟩
  have hn : i ≠ j := fun he => hij.ne (congrArg f he)
  by_cases hx : (places x j).card < w j
  · have hm (y : Word n D) : Raise i j x y ↔ Mix i j x (places x j) y := by
      constructor
      · intro hy a
        rcases hy a with he | ⟨he,hj⟩
        · exact .inl he
        exact .inr ⟨by simp [places,he,hn],.inl he,.inr hj⟩
      intro hy a
      rcases hy a with he | ⟨hs,hx,hya⟩
      · exact .inl he
      have hh := hx.resolve_right (fun he => hs (mem_filter.mpr ⟨mem_univ _,he⟩))
      exact hya.imp (fun hi => hi.trans hh.symm) (fun hj => ⟨hh,hj⟩)
    have hz : F x = 0 := by
      by_contra he
      exact hx.ne (h.content x he j)
    simpa only [shear,test,hm,hz] using h.vanish i j hij x (places x j) hx
  unfold shear
  rw [sum_eq_single x]
  · exact ite_eq_left (show Raise i j x x from fun a => .inl rfl)
  · intro y _ hne
    split
    · rename_i hy
      by_contra hv
      have hs : places x j ⊆ places y j := by
        intro a ha
        rcases hy a with he | ⟨_,he⟩
        · exact mem_filter.mpr ⟨mem_univ _,he.trans (mem_filter.mp ha).2⟩
        exact mem_filter.mpr ⟨mem_univ _,he⟩
      have he := eq_of_subset_of_card_le hs ((h.content y hv j).le.trans (le_of_not_gt hx))
      apply hne
      funext a
      rcases hy a with hh | ⟨ha,hb⟩
      · exact hh
      have hh : a ∈ places x j := he.symm ▸ (show a ∈ places y j by simp [places,hb])
      exact hb.trans (mem_filter.mp hh).2.symm
    · rfl
  · simp

theorem relations_iff_fixed : Relations f w F ↔ Fixed f w F :=
  ⟨Relations.fixed,Fixed.relations⟩

section Joint
variable {L : Type} [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {N : L → ℕ} {r b : ∀ l, A l → ℕ}

/-- The simultaneous two-letter equations define precisely the span
of standard signed products. This applies over an arbitrary field. -/
theorem joint_span (hr : ∀ l, Function.Injective (r l)) (H : Grid N A → K) :
    JointRelations r b H ↔ H ∈ Submodule.span K
      {R | ∃ x : Grid N A, (∀ l, Standard (r l) (b l) (x l)) ∧ R = standardProduct K x} := by
  let S := {R | ∃ x : Grid N A, (∀ l, Standard (r l) (b l) (x l)) ∧ R = standardProduct K x}
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (Submodule.span K S) H).mp
    intro E hE
    by_contra he
    obtain ⟨x,hx,hx'⟩ := h.extract hr E (map_zero E)
      (fun X Y c => by
        change E (X - c • Y) = _
        rw [map_sub,map_smul,smul_eq_mul]) he
    exact hx' ((Submodule.mem_dualAnnihilator _).mp hE _
      (Submodule.subset_span (show standardProduct K x ∈ S from ⟨x,hx,rfl⟩)))
  · intro h
    refine Submodule.span_induction (p := fun H _ => JointRelations r b H) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨x,hx,rfl⟩
      exact prod_relations x hx
    · intro l x
      exact ⟨fun _ h => (h rfl).elim,fun _ _ _ _ _ _ => by simp [test]⟩
    · intro X Y _ _ hx hy l x
      simpa only [Pi.add_apply,neg_one_mul,sub_neg_eq_add] using
        (hx l x).subtract (hy l x) (-1)
    · intro c X _ hx l x
      have hz : Relations (r l) (b l) (0 : Word (N l) (A l) → K) :=
        ⟨fun _ h => (h rfl).elim,fun _ _ _ _ _ _ => by simp [test]⟩
      simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_sub,neg_mul,neg_neg] using
        hz.subtract (hx l x) (-c)

#print axioms relations_iff_fixed
#print axioms joint_span
end Joint
end
end SmithMixed.Flag.Joint.Highest
