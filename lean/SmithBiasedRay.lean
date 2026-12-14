import SmithBiasedProduct

/-! A distinguished coordinate can label all words off one leg. No
support assumption is made along that leg. Each partner index can
then choose its best scalar row independently. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    {A B : L → Type} [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (A l)] [∀ l, DecidableEq (B l)]
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}
    {p : ∀ l, Law (A l)} {q : ∀ l, Law (B l)}
    {l r : L} {k : ∀ i, A i → ℕ} {a : ∀ i,A i}
    {M : ∀ i, Matrix (A i × B i) (A i × B i) K}

variable {g : ∀ i,A r → A i}
    {f : B l → ℕ} {u : A l × B l → ℝ}

def Follows (l r : L) (t : Chart E A) (c : I → E → K) (g : ∀ i,A r → A i) :=
  ∀ j e, c j e ≠ 0 → ∀ i, i ≠ l → t.ix i e = g i (t.ix r e)

def probe (l r : L) (t : Chart E A) (c : I → E → K) (w : A r) (j : I) (y : A l → K) :=
  ∑ e, if t.ix r e = w then c j e * y (t.ix l e) else 0

def oneLeg (l : L) (U : Matrix (A l) (A l) K) :=
  Function.update (fun i => (1 : Matrix (A i) (A i) K)) l U

omit [∀ i,Fintype (A i)] in
theorem hit_probe (h : l ≠ r) (hg : Follows l r t c g)
    {x : ∀ i,A i} {U : Matrix (A l) (A l) K} {j : I}
    (hn : act t (c j) (oneLeg l U) x ≠ 0) :
    (∀ i, i ≠ l → x i = g i (x r)) ∧ probe l r t c (x r) j (U (x l)) ≠ 0 := by
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hc,hp⟩ := mul_ne_zero_iff.mp he
  have hh (i : L) (hi : i ≠ l) : x i = t.ix i e := by
    by_contra hx
    exact prod_ne_zero_iff.mp hp i (mem_univ _) (by simp [oneLeg,hi,hx])
  have hx (i : L) (hi : i ≠ l) : x i = g i (x r) := by
    rw [hh r h.symm]
    exact (hh i hi).trans (hg j e hc i hi)
  refine ⟨hx,Eq.trans_ne ?_ hn⟩
  refine sum_congr rfl fun a _ => ?_
  by_cases hc' : c j a = 0
  · simp [hc']
  split
  · rename_i he'
    have ho (i) (hi : i ∈ univ.erase l) :
        oneLeg l U i (x i) (t.ix i a) = 1 := by
      have hh := (mem_erase.mp hi).1
      rw [hx i hh,hg j a hc' i hh,he']
      simp [oneLeg,hh]
    rw [← mul_prod_erase _ _ (mem_univ l),prod_eq_one ho,mul_one]
    simp [oneLeg]
  rename_i hne
  rw [prod_eq_zero (mem_univ r)
    (by simp [oneLeg,h.symm,Ne.symm hne]),mul_zero]

def Checks (l : L) (t : Chart E A) (c : I → E → K) (p : ∀ i,Law (A i)) :=
  ∀ U,Adapted (p l) U → Carries (Joint.union t c (oneLeg l U)) p

theorem checks_of (l : L) (ht : Balanced t c p) : Checks l t c p := by
  intro U hu
  apply ht
  intro i
  by_cases he : i = l
  · subst i; simpa [oneLeg] using hu
  rw [oneLeg,Function.update_of_ne he]
  exact (block_identity _).adapted

theorem draw (h : l ≠ r) (hg : Follows l r t c g) (ht : Checks l t c p)
    {U : Matrix (A l) (A l) K} (hu : Adapted (p l) U) :
    ∃ v : Law (∀ i,A i), (∀ i, v.map (fun x => x i) = p i) ∧
      ∀ x, 0 < v.w x → (∀ i, i ≠ l → x i = g i (x r)) ∧
        ∃ j, probe l r t c (x r) j (U (x l)) ≠ 0 := by
  obtain ⟨v,hv,he⟩ := ht _ hu
  refine ⟨v,hv,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := active.mp (he x hx)
  obtain ⟨ho,hu'⟩ := hit_probe h hg hj
  exact ⟨ho,j,hu'⟩

theorem best_row (h : l ≠ r) (hg : Follows l r t c g) (ht : Checks l t c p)
    (hp : ∀ i,0 < (p r).w i) {U : Matrix (A l) (A l) K} (hu : Adapted (p l) U)
    (z : A l → ℝ) :
    ∃ (a : A r → A l) (j : A r → I), (∀ d, probe l r t c d (j d) (U (a d)) ≠ 0) ∧
      (p r).mean (fun d => z (a d)) ≤ (p l).mean z := by
  classical
  obtain ⟨v,hv,he⟩ := draw h hg ht hu
  let S := fun d => univ.filter (fun i => ∃ j,probe l r t c d j (U i) ≠ 0)
  have hn (d) : (S d).Nonempty := by
    have hh : 0 < (v.map (fun x => x r)).w d := by rw [hv]; exact hp d
    unfold Law.map at hh
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hh.ne'
    split at hx
    · rename_i hd
      subst d
      exact ⟨x l,mem_filter.mpr ⟨mem_univ _,(he x (lt_of_le_of_ne (v.nn x) (Ne.symm hx))).2⟩⟩
    contradiction
  choose a ha hmin using fun d => exists_min_image (S d) z (hn d)
  choose j hj using fun d => (mem_filter.mp (ha d)).2
  refine ⟨a,j,hj,?_⟩
  rw [← hv r,← hv l,Law.mean_map,Law.mean_map]
  exact v.mean_mono (fun x hx => hmin _ _ (mem_filter.mpr ⟨mem_univ _,(he x hx).2⟩))

#print axioms best_row
end
end SmithMixed.Flag.Joint.Biased
