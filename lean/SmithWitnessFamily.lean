import SmithWitnessStraight

/-! Straightening inside a multilinear contraction. Different active
legs may have different numbers of slots. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K L E : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type}

theorem update_pair (t : Chart E A) (c : E → K) (F : ∀ l, A l → K)
    (l : L) (H : A l → K) :
    pairing t c (Function.update F l H) =
      ∑ e, c e * ((∏ i ∈ univ.erase l, F i (t.ix i e)) * H (t.ix l e)) := by
  apply sum_congr rfl
  intro e _
  rw [← prod_erase_mul _ _ (mem_univ l),Function.update_self]
  refine congrArg (c e * ·) (congrArg (· * H _) (prod_congr rfl fun i hi => ?_))
  rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem update_linear (t : Chart E A) (c : E → K) (F : ∀ l, A l → K)
    (l : L) (H U : A l → K) (a : K) :
    pairing t c (Function.update F l (fun x => H x - a * U x)) =
      pairing t c (Function.update F l H) - a * pairing t c (Function.update F l U) := by
  rw [update_pair,update_pair,update_pair,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring

variable [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {n : L → ℕ} {f w : ∀ l, A l → ℕ}
    {F : ∀ l, Word (n l) (A l) → K}

/-- One product of standard signed column sums suffices whenever
a contraction against tables satisfying the relations is nonzero. -/
theorem straighten (t : Chart E (fun l => Word (n l) (A l))) (c : E → K)
    (hf : ∀ l, Function.Injective (f l)) (h : ∀ l, Relations (f l) (w l) (F l))
    (he : pairing t c F ≠ 0) :
    ∃ x : ∀ l, Word (n l) (A l), (∀ l, Standard (f l) (w l) (x l)) ∧
      pairing t c (fun l => alternant K (group (col (x l))) (x l)) ≠ 0 := by
  classical
  have hh (S : Finset L) : ∃ H, pairing t c H ≠ 0 ∧
      (∀ l, Relations (f l) (w l) (H l)) ∧
      ∀ l ∈ S, ∃ x : Word (n l) (A l), Standard (f l) (w l) x ∧
        H l = alternant K (group (col x)) x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨F,he,h,by simp⟩
    | @insert l S hl ih =>
      obtain ⟨H,hH,hrel,hS⟩ := ih
      let g := fun U => pairing t c (Function.update H l U)
      have hg : g 0 = 0 := by simp [g,update_pair]
      have hne : g (H l) ≠ 0 := by simpa [g] using hH
      obtain ⟨x,hx,hg'⟩ := (hrel l).extract (hf l) g hg (update_linear t c H l) hne
      refine ⟨_,hg',fun i => ?_,fun i hi => ?_⟩
      · by_cases hi : i = l
        · subst i; rw [Function.update_self]; exact hx.relations _
        rw [Function.update_of_ne hi]
        exact hrel i
      · rcases mem_insert.mp hi with rfl | hs
        · exact ⟨x,hx,Function.update_self _ _ _⟩
        rw [Function.update_of_ne (show i ≠ l by rintro rfl; contradiction)]
        exact hS i hs
  obtain ⟨H,hH,_,hS⟩ := hh univ
  choose x hx hx' using fun l => hS l (mem_univ _)
  exact ⟨x,hx,by rw [← funext hx']; exact hH⟩

#print axioms straighten
end
end SmithMixed.Flag.Joint.Highest
