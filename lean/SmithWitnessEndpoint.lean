import SmithWitnessFamily


/-! Insert auxiliary basis inputs after straightening. Removing all
columns touching an auxiliary position loses at most one slot per row
per auxiliary position. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset BlockWord
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] {n a : ℕ}

theorem alt_shift_right (K : Type) [Field K] {G : Subgroup (Slots n)} {b : Slots n}
    (hb : b ∈ G) (x y : Word n D) :
    alternant K G x (shift b y) = signed K G b * alternant K G x y := by
  classical
  rw [forward,forward,← Equiv.sum_comp (Equiv.mulRight b),mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Equiv.coe_mulRight,signed_mul c hb,shift_right]
  ring

def regular (x : Word (n+a) D) (i : Fin n) := col x (i.castAdd a)
def fix (K : Type) [Field K] (x : Word (n+a) D) (u : Word a D) (y : Word n D) :=
  alternant K (group (col x)) x (Fin.append y u)

theorem lift_regular (x : Word (n+a) D) {g : Slots n} (hg : g ∈ group (regular x)) :
    joinSlots (g,(1 : Slots a)) ∈ group (col x) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa [joinSlots] using (show col x ((g i).castAdd a) = col x (i.castAdd a) from hg i)
  | right i => simp [joinSlots]

theorem lift_sign (K : Type) [Field K] (x : Word (n+a) D) {g : Slots n}
    (hg : g ∈ group (regular x)) :
    signed K (group (col x)) (joinSlots (g,(1 : Slots a))) = signed K (group (regular x)) g := by
  have he : joinSlots (g,(1 : Slots a)) = finSumFinEquiv.permCongr (Equiv.sumCongr g 1) := rfl
  simp only [signed,ite_eq_left (lift_regular x hg),ite_eq_left hg,he,
    Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
  simp

omit [DecidableEq D] in
theorem lift_shift (g : Slots n) (y : Word n D) (u : Word a D) :
    Fin.append (shift g y) u = shift (joinSlots (g,(1 : Slots a))) (Fin.append y u) := by
  funext i
  induction i using Fin.addCases <;> simp [joinSlots,shift]

theorem fixed_free (K : Type) [Field K] (x : Word (n+a) D) (u : Word a D) :
    FreeAlternating (group (regular x)) (fix K x u) := by
  refine ⟨fun g hg y => ?_,fun y hy g hg h hh he => ?_⟩
  · rw [fix,lift_shift,alt_shift_right _ (lift_regular x hg),lift_sign _ _ hg]
    rfl
  obtain ⟨σ,hσ,hxy⟩ := supported hy
  apply Equiv.ext
  intro i
  have hv : y (g i) = y (h i) := congrFun he i
  have ht : σ ((g i).castAdd a) = σ ((h i).castAdd a) := by
    refine col_unique ((hσ _).trans (((hg i).trans (hh i).symm).trans (hσ _).symm)) ?_
    change shift σ x ((g i).castAdd a) = shift σ x ((h i).castAdd a)
    rw [hxy,Fin.append_left,Fin.append_left,hv]
  have ht' := congrArg Fin.val (σ.injective ht)
  exact Fin.ext ht'

def skip (S : Finset ℕ) (n : ℕ) := (range n \ S).card

theorem skip_lt {S : Finset ℕ} {i j : ℕ} (hi : i ∉ S) (h : i < j) : skip S i < skip S j := by
  apply card_lt_card
  refine ⟨fun k hk => mem_sdiff.mpr ⟨mem_range.mpr
    ((mem_range.mp (mem_sdiff.mp hk).1).trans h),(mem_sdiff.mp hk).2⟩,fun hn => ?_⟩
  exact lt_irrefl i (mem_range.mp (mem_sdiff.mp
    (hn (mem_sdiff.mpr ⟨mem_range.mpr h,hi⟩))).1)

theorem skip_unique {S : Finset ℕ} {i j : ℕ} (hi : i ∉ S) (hj : j ∉ S)
    (h : skip S i = skip S j) : i = j := by
  rcases lt_trichotomy i j with hl | he | hl
  · exact ((skip_lt hi hl).ne h).elim
  · exact he
  · exact ((skip_lt hj hl).ne h.symm).elim

theorem skip_exists {S : Finset ℕ} {n j : ℕ} (h : j < skip S n) :
    ∃ k, k < n ∧ k ∉ S ∧ skip S k = j := by
  have he : (range n \ S).image (skip S) = range (skip S n) := by
    apply eq_of_subset_of_card_le
    · intro _ h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      exact mem_range.mpr (skip_lt (mem_sdiff.mp hi).2 (mem_range.mp (mem_sdiff.mp hi).1))
    · rw [card_range,card_image_of_injOn]
      · exact le_rfl
      exact fun _ ha _ hb => skip_unique (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (show j ∈ (range n \ S).image (skip S) by
    rw [he]; exact mem_range.mpr h)
  exact ⟨k,mem_range.mp (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2,hk'⟩

variable [Fintype D]

theorem fixed_diagram {x : Word (n+a) D} {u : Word a D} {y : Word n D}
    {q : Law D} {w : D → ℕ} {t : ℕ} (hw : Content w x)
    (hq : ∀ i, n * q.w i ≤ (w i : ℝ) + t) (hy : fix K x u y ≠ 0) :
    Diagram q (t+a) y (group (regular x)) := by
  classical
  obtain ⟨σ,hσ,hxy⟩ := supported hy
  let S := univ.image (fun i : Fin a => col x (i.natAdd n))
  let v := fun i => skip S (w i)
  have hc (i : D) : w i ≤ v i + a := by
    have hh := card_sdiff_add_card (range (w i)) S
    have hle : S.card ≤ a := card_image_le.trans (by simp)
    exact (card_range _).symm.le.trans ((card_le_card (subset_union_left (s₂ := S))).trans
      (hh.symm.le.trans (Nat.add_le_add_left hle _)))
  have obtain_slot (r : Cells v) :
      ∃ j : Fin n, y j = r.1 ∧ regular x j ∉ S ∧ skip S (regular x j) = r.2.val := by
    obtain ⟨k,hk,hk',hk''⟩ := skip_exists (S := S) (n := w r.1)
      (j := r.2.val) r.2.isLt
    obtain ⟨b,hb,hb'⟩ := at_col (x := x) (i := r.1) (k := k)
      (by rw [hw]; exact hk)
    have hp : col x (σ.symm b) = k := by simpa using ((group _).inv_mem hσ b).trans hb'
    have hpy : Fin.append y u (σ.symm b) = r.1 := by rw [← hxy]; simpa [shift] using hb
    generalize σ.symm b = p at hp hpy
    induction p using Fin.addCases with
    | left j =>
      have he : regular x j = k := hp
      exact ⟨j,by rwa [Fin.append_left] at hpy,by rw [he]; exact hk',by rw [he]; exact hk''⟩
    | right j => exact (hk' (mem_image.mpr ⟨j,mem_univ _,hp⟩)).elim
  choose e he hn ht using obtain_slot
  have hi : Function.Injective e := by
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    have hh : i = j := (he _).symm.trans ((congrArg y h).trans (he _))
    subst j
    have h' := (ht _).symm.trans ((congrArg (skip S ∘ regular x) h).trans (ht _))
    exact congrArg (Sigma.mk i) (Fin.ext h')
  refine ⟨v,⟨e,hi⟩,fun i => ?_,he,fun r s h =>
    swap_mem (skip_unique (hn r) (hn s) ((ht r).trans (h.trans (ht s).symm)))⟩
  have hh : (w i : ℝ) ≤ v i + (a : ℝ) := by exact_mod_cast hc i
  rw [Nat.cast_add]
  linarith [hq i]

#print axioms fixed_free
#print axioms fixed_diagram
end
end SmithMixed.Flag.Joint.Highest
