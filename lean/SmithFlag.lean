import SmithFilter
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! Simultaneous splitting of a testing flag and any prescribed refinement
of the probability flag. The proof uses row operations over an arbitrary
field and takes no algebraic closure. -/
namespace SmithMixed.Flag
open Matrix Finset Price
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Row operations inside probability blocks that preserve a support
lower bound measured by z. -/
def Allowed (p : Law I) (z : I → ℝ) (R : Matrix I I K) : Prop :=
  R.det ≠ 0 ∧ ∀ i j, R i j ≠ 0 → p.w i = p.w j ∧ z j ≤ z i

variable {p : Law I} {z : I → ℝ} {M R : Matrix I I K}

theorem allowed_one (p : Law I) (z : I → ℝ) : Allowed p z (1 : Matrix I I K) := by
  refine ⟨by simp,fun i j h => ?_⟩
  have he : i = j := by by_contra hn; exact h (one_apply_ne hn)
  simp [he]

theorem Allowed.adapted (h : Allowed p z R) (hM : Adapted p M) : Adapted p (R*M) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero h.1 hM.1,fun i j hn => ?_⟩
  by_contra! hlt
  apply hn
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  by_contra hne
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hne
  exact hlt.not_ge ((h.2 _ _ hl).1.le.trans (hM.2 _ _ hr))

theorem Allowed.add_row (h : Allowed p z R) {i j : I} (hne : i ≠ j)
    (hp : p.w i = p.w j) (hz : z j ≤ z i) (c : K) :
    Allowed p z (R.updateRow i (R i + c • R j)) := by
  refine ⟨by rw [det_updateRow_add_smul_self _ hne]; exact h.1,fun k l hn => ?_⟩
  by_cases hk : k = i
  · subst k
    by_cases hi : R i l = 0
    · have hj : R j l ≠ 0 := by
        intro hj
        exact hn (by simp [hi,hj])
      exact ⟨hp.trans (h.2 _ _ hj).1,(h.2 _ _ hj).2.trans hz⟩
    exact h.2 _ _ hi
  rw [updateRow_ne hk] at hn
  exact h.2 _ _ hn

def Leads (f : I → ℕ) (N : Matrix I I K) (k : I → I) : Prop :=
  ∀ i, N i (k i) ≠ 0 ∧ ∀ j, N i j ≠ 0 → f (k i) ≤ f j

theorem leads_exist (h : Adapted p M) (f : I → ℕ) : ∃ k, Leads f M k := by
  classical
  obtain ⟨σ,hs,_⟩ := pivots h
  have hex (i : I) : ∃ j, M i j ≠ 0 ∧ ∀ l, M i l ≠ 0 → f j ≤ f l := by
    have hne : (univ.filter fun j => M i j ≠ 0).Nonempty :=
      ⟨σ.symm i,mem_filter.mpr ⟨mem_univ _,by simpa using hs (σ.symm i)⟩⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image _ f hne
    exact ⟨j,(mem_filter.mp hj).2,fun l hl => hmin l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
  exact Classical.axiomOfChoice hex

variable {f : I → ℕ} {k : I → I}

theorem leading_level (h : Adapted p M) (hk : Leads f M k)
    (hf : ∀ i j, p.w i < p.w j → f i < f j) (i : I) : p.w i = p.w (k i) := by
  obtain ⟨σ,hs,he⟩ := pivots h
  obtain ⟨j,rfl⟩ := σ.surjective i
  refine (h.2 _ _ (hk _).1).eq_of_not_lt ?_
  intro hlt
  rw [he] at hlt
  exact (hf _ _ hlt).not_ge ((hk _).2 j (hs j))

/-- If two rows lead in the same column, subtract a multiple of the
lower-test-weight row. This raises exactly one leading position. -/
theorem improve (h : Allowed p z R) (hM : Adapted p M)
    (hf : ∀ i j, p.w i < p.w j → f i < f j) (hin : Function.Injective f)
    (hk : Leads f (R*M) k) {i j : I} (hne : i ≠ j) (he : k i = k j) (hz : z j ≤ z i) :
    ∃ (S : Matrix I I K) (l : I → I), Allowed p z S ∧ Leads f (S*M) l ∧
      (∑ x, f (k x)) < ∑ x, f (l x) := by
  have hp := leading_level (h.adapted hM) hk hf
  let c := -((R*M) i (k i) / (R*M) j (k i))
  let S := R.updateRow i (R i + c • R j)
  have hs : Allowed p z S := h.add_row hne (by rw [hp i,hp j,he]) hz c
  obtain ⟨l,hl⟩ := leads_exist (hs.adapted hM) f
  have hj : (R*M) j (k i) ≠ 0 := by rw [he]; exact (hk j).1
  have eq (a : I) : (S*M) i a = (R*M) i a + c * (R*M) j a := by
    unfold S
    rw [updateRow_mul,updateRow_self,add_vecMul,smul_vecMul]
    rfl
  have hlt : f (k i) < f (l i) := by
    have hh := (hl i).1
    rw [eq] at hh
    by_contra! hle
    rcases hle.eq_or_lt with h' | h'
    · rw [hin h'] at hh
      exact hh (by simp [c,div_mul_cancel₀ _ hj])
    · have h1 : (R*M) i (l i) = 0 := by
        by_contra hn
        exact h'.not_ge ((hk i).2 _ hn)
      have h2 : (R*M) j (l i) = 0 := by
        by_contra hn
        rw [he] at h'
        exact h'.not_ge ((hk j).2 _ hn)
      simp [h1,h2] at hh
  refine ⟨S,l,hs,hl,sum_lt_sum (fun x _ => ?_) ⟨i,mem_univ _,hlt⟩⟩
  by_cases hx : x = i
  · exact hx.symm ▸ hlt.le
  apply (hk x).2
  have hh := (hl x).1
  unfold S at hh
  rwa [updateRow_mul,updateRow_ne hx] at hh

theorem echelon (hM : Adapted p M) (z : I → ℝ)
    (hf : ∀ i j, p.w i < p.w j → f i < f j) (hin : Function.Injective f) :
    ∃ (R : Matrix I I K) (σ : Equiv.Perm I), Allowed p z R ∧
      (∀ i, p.w (σ i) = p.w i) ∧ (∀ i j, (R*M) (σ i) j ≠ 0 → f i ≤ f j) := by
  classical
  let s := univ.filter (fun k : I → I => ∃ R : Matrix I I K, Allowed p z R ∧ Leads f (R*M) k)
  obtain ⟨l,hl⟩ := leads_exist hM f
  have hn : s.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,1,allowed_one _ _,by simpa⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image s (fun k => ∑ i, f (k i)) hn
  obtain ⟨R,hr,hle⟩ := (mem_filter.mp hk).2
  have hbad {i j : I} (hne : i ≠ j) (he : k i = k j) (hz : z j ≤ z i) : False := by
    obtain ⟨S,u,hs,hu,hu'⟩ := improve hr hM hf hin hle hne he hz
    exact hu'.not_ge (hmax u (mem_filter.mpr ⟨mem_univ _,S,hs,hu⟩))
  have hi : Function.Injective k := by
    intro i j he
    by_contra hn
    rcases le_total (z i) (z j) with hz | hz
    · exact hbad (Ne.symm hn) he.symm hz
    · exact hbad hn he hz
  let σ : Equiv.Perm I := (Equiv.ofBijective k ⟨hi,Finite.injective_iff_surjective.mp hi⟩).symm
  have hs (i : I) : k (σ i) = i := σ.symm_apply_apply _
  refine ⟨R,σ,hr,fun i => ?_,fun i j hij => ?_⟩
  · simpa only [hs] using leading_level (hr.adapted hM) hle hf (σ i)
  · simpa only [hs] using (hle (σ i)).2 j hij

variable {α : Type} [LinearOrder α]

omit [DecidableEq I] in
theorem refine_order (a : I → α) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, a i < a j → f i < f j := by
  let s (i : I) := toLex (a i,Fintype.equivFin I i)
  let t (i : I) := univ.filter fun j => s j < s i
  have hs {i j : I} (h : s i < s j) : (t i).card < (t j).card := by
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hk).2.trans h)⟩,?_⟩
    intro hi
    exact lt_irrefl _ (mem_filter.mp (hi (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  refine ⟨fun i => (t i).card,fun i j hij => ?_,
    fun i j h => hs (Prod.Lex.toLex_lt_toLex.mpr (.inl h))⟩
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · exact ((hs h).ne hij).elim
  · exact (Fintype.equivFin I).injective (congrArg (fun x => (ofLex x).2) h)
  · exact ((hs h).ne hij.symm).elim

/-- Choose a z-compatible row operation and label the new rows by their
pivot columns. The product then respects the requested refined order. -/
theorem split (hM : Adapted p M) (z : I → ℝ) (a : I → α)
    (ha : ∀ i j, p.w i < p.w j → a i < a j) :
    ∃ (N : Matrix I I K) (σ : Equiv.Perm I),
      (∀ i, p.w (σ i) = p.w i) ∧
      (∀ i j, N i j ≠ 0 → z j ≤ z (σ i)) ∧
      (N*M).det ≠ 0 ∧ (∀ i j, (N*M) i j ≠ 0 → a i ≤ a j) := by
  obtain ⟨f,hin,hf⟩ := refine_order a
  obtain ⟨R,σ,hr,hs,he⟩ := echelon hM z (fun i j h => hf i j (ha i j h)) hin
  refine ⟨R.submatrix σ id,σ,hs,fun i j h => (hr.2 _ _ h).2,?_,?_⟩
  · rw [det_mul,det_permute]
    exact mul_ne_zero (mul_ne_zero ((Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ)).ne_zero) hr.1) hM.1
  · intro i j h
    change (R*M) (σ i) j ≠ 0 at h
    exact le_of_not_gt fun h' => (hf _ _ h').not_ge (he i j h)

#print axioms echelon
#print axioms split
end
end SmithMixed.Flag
