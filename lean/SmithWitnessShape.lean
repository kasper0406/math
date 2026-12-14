import SmithWitnessBallot

/-! Give each occurrence its column number in the row of its own letter.
For a leading word the columns increase strictly in the prescribed order. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] {n : ℕ} {x : Word n D}

def group (b : Fin n → ℕ) : Subgroup (Slots n) where
  carrier := {a | ∀ k, b (a k) = b k}
  one_mem' _ := rfl
  mul_mem' {a c} ha hc k := (ha (c k)).trans (hc k)
  inv_mem' {a} ha k := by simpa using (ha (a⁻¹ k)).symm

theorem swap_mem {b : Fin n → ℕ} {a c : Fin n} (h : b a = b c) :
    Equiv.swap a c ∈ group b := Equiv.apply_swap_eq_self h

theorem col_bound (x : Word n D) (a : Fin n) : col x a < (places x (x a)).card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h =>
    (lt_irrefl a) (mem_filter.mp (h (show a ∈ places x (x a) by simp [places]))).2⟩

theorem col_strict {a b : Fin n} (h : a < b) (he : x a = x b) : col x a < col x b := by
  unfold col
  rw [← he]
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩,
    fun hn => ?_⟩
  exact (lt_irrefl a) (mem_filter.mp (hn (mem_filter.mpr ⟨by simp [places],h⟩))).2

theorem col_unique {a b : Fin n} (hc : col x a = col x b) (he : x a = x b) : a = b := by
  rcases lt_trichotomy a b with hl | h | hl
  · exact ((col_strict hl he).ne hc).elim
  · exact h
  · exact ((col_strict hl he.symm).ne hc.symm).elim

theorem col_range (x : Word n D) (i : D) : (places x i).image (col x) = range (places x i).card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have he := (mem_filter.mp ha).2
    exact mem_range.mpr ((col_bound x a).trans_eq (by rw [he]))
  · rw [card_range,card_image_of_injOn]
    exact fun a ha b hb hc =>
      col_unique hc ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem at_col {i : D} {k : ℕ} (h : k < (places x i).card) :
    ∃ a : Fin n, x a = i ∧ col x a = k := by
  have hh := mem_range.mpr h
  rw [← col_range] at hh
  simpa [places] using hh

theorem group_free {a b : Slots n} (ha : a ∈ group (col x)) (hb : b ∈ group (col x))
    (h : shift a x = shift b x) : a = b := by
  exact Equiv.ext fun k => col_unique ((ha k).trans (hb k).symm) (congrFun h k)

structure Standard (f w : D → ℕ) (x : Word n D) : Prop where
  content : Content w x
  order : ∀ a b, col x a = col x b → a < b → f (x a) < f (x b)
  length : ∀ i j, f i < f j → w j ≤ w i

variable [Fintype D] {f w : D → ℕ} {F : Word n D → K}

theorem Relations.standard (h : Relations f w F) (hf : Function.Injective f) (hx : First f F x) :
    Standard f w x := by
  refine ⟨h.content x hx.1,fun a b hc hab => ?_,fun i j hij => ?_⟩
  · apply lt_of_le_of_ne
    · by_contra! hlt
      have hh := h.ballot hx a (x b) hlt
      have he : ((places x (x b)).filter (· < a)).card ≤ col x b :=
        card_le_card fun _ h => mem_filter.mpr
          ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hab⟩
      exact (hh.trans_le he).ne hc
    exact fun hh => hab.ne (col_unique hc (hf hh))
  · by_contra! he
    obtain ⟨a,ha,hc⟩ := at_col (x := x) (i := j) (k := w i)
      (by rw [h.content _ hx.1]; exact he)
    have hh := h.ballot hx a i (by rw [ha]; exact hij)
    rw [hc,← h.content _ hx.1 i] at hh
    exact hh.not_ge (card_filter_le _ _)

omit [Fintype D] in
theorem Standard.minimal (h : Standard f w x) {a : Slots n} (ha : a ∈ group (col x)) :
    key f x ≤ key f (shift a x) := by
  classical
  by_cases hh : ∀ i, a i = i
  · exact le_of_eq (congrArg (key f) (funext fun i => congrArg x (hh i).symm))
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  let S := univ.filter (fun j => a j ≠ j)
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.min' hn
  have he (k : Fin n) (hk : k < j) : a k = k := by
    by_contra hne
    exact hk.not_ge (S.min'_le k (mem_filter.mpr ⟨mem_univ _,hne⟩))
  have hj : j < a j := by
    have hh' : a j ≠ j := (mem_filter.mp (S.min'_mem hn)).2
    exact lt_of_not_ge (fun hl => hh' (a.injective (he (a j) (hl.lt_of_ne hh'))))
  exact le_of_lt (show key f x < key f (shift a x) from
    ⟨j,fun k hk => congrArg (fun z => f (x z)) (he k hk).symm,
      h.order _ _ (ha j).symm hj⟩)

#print axioms Relations.standard
#print axioms Standard.minimal
end
end SmithMixed.Flag.Joint.Highest
