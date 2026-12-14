import SmithBranchSeparate

/-! Full three-binary-leg tensorization for a uniformly balanced
first family against every filtered partner over an algebraically
closed field. All passive labels are allowed on either side. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

def mark (j i : Bit) : ℝ := if i = j then 1 else 0

theorem mark_inj (j : Bit) : Function.Injective (mark j) := by
  intro i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num [mark]

theorem mark_half (l : Arm) (j : Bit) : (fair l).mean (mark j) = 1/2 := by
  fin_cases j <;> norm_num [fair,uniform,Law.mean,mark,Bit,Fin.sum_univ_succ]

def preference (b : Arm) (j : Bit) (i : Arm) := mark (if i = b then j else 1)

theorem tied {a b : Arm} (hne : a ≠ b) (j : Bit) (y : Label)
    (hy : y a = 1 → y b = j → False) :
    preference b j a (y a) + preference b j b (y b) ≤ 1 := by
  by_cases ha : y a = 1
  · simp [preference,mark,hne,ha,show y b ≠ j from hy ha]
  simp [preference,mark,hne,ha]
  split <;> norm_num

theorem saturated {a b : Arm} (hne : a ≠ b) (j : Bit)
    (u : Law Label) (hu : ∀ l, u.map (fun x => x l) = fair l)
    (hh : ∀ y, 0 < u.w y → y a = 1 → y b = j → False)
    (x : Label) (hx : 0 < u.w x) :
    preference b j a (x a) + preference b j b (x b) = 1 := by
  let f (z : Label) := preference b j a (z a) + preference b j b (z b)
  have he : u.mean f = 1 := by
    unfold f
    rw [Law.mean_add,← Law.mean_map u (fun x => x a) (preference b j a),
      ← Law.mean_map u (fun x => x b) (preference b j b),hu,hu]
    unfold preference
    rw [mark_half,mark_half]
    norm_num
  have ht := tied hne j x (hh x hx)
  by_contra hn
  have hs : u.mean f < u.mean (fun _ => 1) := by
    refine sum_lt_sum (fun y _ => ?_) ⟨x,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne ht hn) hx⟩
    by_cases hy : 0 < u.w y
    · exact mul_le_mul_of_nonneg_left (tied hne j _ (hh y hy)) hy.le
    simp [le_antisymm (not_lt.mp hy) (u.nn y)]
  rw [he,u.mean_const] at hs
  exact lt_irrefl _ hs

theorem flat_product (ht : Balanced t c fair) (l : Arm) (hf : Flat t c l)
    (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  obtain ⟨a,b,ha⟩ := trio l
  obtain ⟨x,u,hu⟩ := dualcol l ht 1 one_ne_zero
  have hn : col t c l x u ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨G,r,f,hg,hz,hr,hf'⟩ := move_factor l ha ht hf x u hn
  let g := preference b (x b)
  have hi (j) : Function.Injective (g j) := mark_inj _
  obtain ⟨v,hv,he⟩ := ht G (fun j => ⟨hg j,fun _ _ _ => le_rfl⟩)
  have hne (y) (hy : 0 < v.w y) : f y ≠ 0 := by
    obtain ⟨i,hi⟩ := active.mp (he y hy)
    exact hf' i y hi
  refine transport G hg (fun _ _ _ => rfl)
    (exposed_product (t := cube) (u := v) hv hi ?_ hs)
  intro y hy
  refine ⟨r (y l),?_⟩
  rw [computed]
  refine ⟨by simpa [hr] using hne _ hy,?_⟩
  intro z hact ho
  rw [hr] at hact
  have hh : y l = z l := by by_contra h; simp [h] at hact
  have hu := saturated ha.ab (x b) v hv (fun k hk he h => hne _ hk (hz k he h)) y hy
  have hl := tied ha.ab (x b) z (fun he h => (mul_ne_zero_iff.mp hact).2 (hz z he h))
  change g a (y a) + g b (y b) = 1 at hu
  change g a (z a) + g b (z b) ≤ 1 at hl
  change ∀ i, g i (y i) ≤ g i (z i) at ho
  funext k
  rcases ha.all k with hk|hk|hk <;> subst k
  · exact hh.symm
  · apply hi
    linarith [ho a,ho b]
  apply hi
  linarith [ho a,ho b]

theorem mixed [IsAlgClosed K] (ht : Balanced t c fair) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  by_cases h : ∀ l, ∃ (x y : Label) (w : I → K), minor t (blend c w) l x y ≠ 0
  · exact binary ht h hs
  push Not at h
  obtain ⟨l,hl⟩ := h
  exact flat_product ht l hl hs

#print axioms flat_product
#print axioms mixed
end
end SmithMixed.Flag.Joint.Branch
