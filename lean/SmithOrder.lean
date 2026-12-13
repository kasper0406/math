import SmithFlagProduct

/-! Testing orders need not refine the probability order. A triangular
product has all principal minors nonzero. Its low-probability principal
blocks control the change in weighted test means. -/

namespace SmithMixed.Flag
open Price Matrix Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {M N : Matrix I I K} {p : Law I}

theorem matching (hd : M.det ≠ 0) : ∃ σ : Equiv.Perm I, ∀ i, M (σ i) i ≠ 0 := by
  rw [det_apply'] at hd
  obtain ⟨σ,_,hn⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact ⟨σ,fun i => prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2 i (mem_univ _)⟩

theorem tri_det {f : I → ℕ} (hi : Function.Injective f)
    (ht : ∀ i j, M i j ≠ 0 → f i ≤ f j) :
    M.det = ∏ i, M i i := by
  rw [det_apply', sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro σ _ hs
    suffices ∏ i, M (σ i) i = 0 by rw [this,mul_zero]
    by_contra hn
    have hh := perm_eq (fun i => (f i : ℝ)) σ (fun i =>
      Nat.cast_le.mpr (ht _ _ (prod_ne_zero_iff.mp hn _ (mem_univ _))))
    exact hs (Equiv.ext fun i => hi (Nat.cast_injective (R := ℝ) (hh i)))
  · simp

theorem principal {f : I → ℕ} (hi : Function.Injective f)
    (ht : ∀ i j, M i j ≠ 0 → f i ≤ f j) (hd : M.det ≠ 0)
    (s : I → Prop) [DecidablePred s] : (M.toSquareBlockProp s).det ≠ 0 := by
  rw [tri_det hi ht] at hd
  rw [tri_det (M := M.toSquareBlockProp s) (f := fun i : Subtype s => f i.1) (hi.comp Subtype.val_injective)
    (fun i j h => ht i j h)]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mp hd i.val (mem_univ _)

theorem low_block (hM : Adapted p M) (b : ℝ) :
    let S := fun i => p.w i < b
    (N*M).toSquareBlockProp S = N.toSquareBlockProp S * M.toSquareBlockProp S := by
  intro S
  ext i j
  change (N*M) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro k hk
    by_cases hz : M k j.val = 0
    · simp [hz]
    exact (hk ⟨⟨k,lt_of_le_of_lt (hM.2 _ _ hz) j.property⟩,rfl⟩).elim
  · intro k
    rfl

theorem low_sum {z : I → ℝ} {σ : Equiv.Perm I} {f : I → ℕ}
    (hM : Adapted p M) (hz : ∀ i j, N i j ≠ 0 → z j ≤ z (σ i))
    (hi : Function.Injective f) (ht : ∀ i j, (N*M) i j ≠ 0 → f i ≤ f j)
    (hd : (N*M).det ≠ 0) (b : ℝ) :
    ∑ i : {i // p.w i < b}, z i.val ≤ ∑ i : {i // p.w i < b}, z (σ i.val) := by
  have he := principal hi ht hd (fun i => p.w i < b)
  rw [low_block hM b, Matrix.det_mul] at he
  obtain ⟨π,hπ⟩ := matching (mul_ne_zero_iff.mp he).1
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hz (π i) i (hπ i))) ?_
  exact (Equiv.sum_comp π (fun i => z (σ i.val))).le

omit [DecidableEq I] in
theorem clipped_le {g : I → ℝ}
    (h : ∀ b : ℝ, (∑ i, if b ≤ p.w i then g i else 0) ≤ 0)
    (s : Finset ℝ) (h0 : 0 ∈ s)
    (hs : ∀ i, p.w i ≤ s.max' ⟨0,h0⟩ → p.w i ∈ s) :
    ∑ i, min (p.w i) (s.max' ⟨0,h0⟩) * g i ≤ 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let b := s.max' ⟨0,h0⟩
    have hb : b ∈ s := s.max'_mem _
    rcases (show 0 ≤ b from le_max' s _ h0).eq_or_lt with he | hp
    · change ∑ i, min (p.w i) b * g i ≤ 0
      simp only [← he,min_eq_right (p.nn _),zero_mul,sum_const_zero,le_refl]
    let t := s.erase b
    have ht : 0 ∈ t := mem_erase.mpr ⟨hp.ne,h0⟩
    let a := t.max' ⟨0,ht⟩
    have ha : a ∈ t := t.max'_mem _
    have hab : a < b := lt_of_le_of_ne (le_max' s _ (mem_erase.mp ha).2) (mem_erase.mp ha).1
    have ht' (i : I) (hi : p.w i ≤ a) : p.w i ∈ t :=
      mem_erase.mpr ⟨(hi.trans_lt hab).ne,hs i (hi.trans hab.le)⟩
    have he (i : I) : min (p.w i) b * g i =
        min (p.w i) a * g i + (b-a) * (if b ≤ p.w i then g i else 0) := by
      rcases le_or_gt b (p.w i) with hi | hi
      · rw [min_eq_right hi, min_eq_right (hab.le.trans hi), ite_eq_left hi]
        ring
      · have hk : p.w i ≤ a :=
          le_max' t _ (mem_erase.mpr ⟨hi.ne,hs i hi.le⟩)
        rw [min_eq_left hi.le, min_eq_left hk, ite_eq_right hi.not_ge, mul_zero, add_zero]
    change ∑ i, min (p.w i) b * g i ≤ 0
    simp only [he,sum_add_distrib,← Finset.mul_sum]
    exact add_nonpos (ih t (erase_ssubset hb) ht ht')
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (h b))

theorem order_mean {z : I → ℝ} {σ : Equiv.Perm I} {f : I → ℕ}
    (hM : Adapted p M) (hz : ∀ i j, N i j ≠ 0 → z j ≤ z (σ i))
    (hi : Function.Injective f) (ht : ∀ i j, (N*M) i j ≠ 0 → f i ≤ f j)
    (hd : (N*M).det ≠ 0) : p.mean (fun i => z (σ i)) ≤ p.mean z := by
  let g (i : I) := z (σ i) - z i
  have hh (b : ℝ) : ∑ i, (if b ≤ p.w i then g i else 0) ≤ 0 := by
    have he := Fintype.sum_subtype_add_sum_subtype (fun i => p.w i < b) g
    have hl : 0 ≤ ∑ i : {i // p.w i < b}, g i.val := by
      simpa only [g,sum_sub_distrib,sub_nonneg] using low_sum hM hz hi ht hd b
    have hx : ∑ i, g i = 0 := by
      simp only [g,sum_sub_distrib,Equiv.sum_comp,sub_self]
    rw [← sum_filter, sum_subtype _ (p := fun i => ¬ p.w i < b) (by simp)]
    linarith
  let s := insert (0:ℝ) (univ.image p.w)
  have h0 : 0 ∈ s := mem_insert_self _ _
  have hs (i : I) : p.w i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have he (i : I) : min (p.w i) (s.max' ⟨0,h0⟩) = p.w i := min_eq_left (le_max' s _ (hs i))
  simpa only [he,Law.mean,g,mul_sub,sum_sub_distrib,sub_nonpos] using
    clipped_le hh s h0 (fun i _ => hs i)

variable {α : Type} [LinearOrder α]

/-- Row reduction can put any column order first. The resulting
permutation of the test values can only decrease their weighted mean. -/
theorem arbitrary_split (hM : Adapted p M) (z : I → ℝ) (a : I → α) :
    ∃ (N : Matrix I I K) (σ : Equiv.Perm I),
      p.mean (fun i => z (σ i)) ≤ p.mean z ∧
      (∀ i j, N i j ≠ 0 → z j ≤ z (σ i)) ∧
      (N*M).det ≠ 0 ∧ (∀ i j, (N*M) i j ≠ 0 → a i ≤ a j) := by
  obtain ⟨f,hi,hf⟩ := refine_order a
  have hn : 0 < Fintype.card I := by
    by_contra! h
    let _inst := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have hx := p.total
    simp at hx
  let u : Law I := ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity,
    by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]⟩
  have hu : Adapted u M := ⟨hM.1,fun _ _ _ => le_rfl⟩
  obtain ⟨N,σ,_,hz,hd,ht⟩ := split hu z f (by intro i j h; exact (lt_irrefl _ h).elim)
  refine ⟨N,σ,order_mean hM hz hi ht hd,hz,hd,fun i j h => ?_⟩
  exact le_of_not_gt fun h' => (hf _ _ h').not_ge (ht _ _ h)

variable {L E : Type} [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]

/-- Sufficiency only. The chosen scores need not respect the original
flag. Neither positivity of marginal weights nor exposed faces are required. -/
theorem arbitrary_order {t : Chart E A} {c : E → K}
    {p : ∀ l, Law (A l)} {a : ∀ l, A l → α}
    (h : Refined t c p a) : FlagBalance t c p := by
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  choose N σ hs hz hd he using fun l => arbitrary_split (hM l) (z l) (a l)
  have hc := h (fun l => N l * M l) (fun l => ⟨hd l,he l⟩)
  exact (hc.test (fun l i => z l (σ l i)) b (test_change hb hz)).trans
    (sum_le_sum fun l _ => hs l)

#print axioms order_mean
#print axioms arbitrary_split
#print axioms arbitrary_order
end
end SmithMixed.Flag
