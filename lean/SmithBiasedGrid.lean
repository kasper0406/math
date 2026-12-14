import SmithBiasedFlat
import SmithBranchChange

/-! All biased laws on a trivalent site, when the first family has
only rank-one mixtures along one of the legs. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open Branch

variable {K L I : Type} [Field K] [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    {c : I → (∀ i,A i) → K} {p : ∀ i,Law (A i)}
    {o l r : L} {k : ∀ i,A i → ℕ}

def unfoldLeg (o : L) (c : I → (∀ i,A i) → K) (j : I) (y : ∀ i,A i) (i : A o) :=
  c j (Function.update y o i)

theorem leg_full (o : L) (hp : ∀ i,0 < (p o).w i) (h : Balanced (grid A) c p) :
    Full (unfoldLeg o c) := by
  intro v hv
  obtain ⟨j,y,he⟩ := Highest.full_slice o hp h v hv
  refine ⟨j,y,Eq.trans_ne ?_ he⟩
  have hi : Function.Injective (Function.update y o) := by
    intro i j h
    simpa using congrFun h o
  refine Fintype.sum_of_injective (Function.update y o) hi _ _ ?_ ?_
  · intro x hx
    have hu : ∃ k, k ≠ o ∧ y k ≠ x k := by
      by_contra! h
      exact hx ⟨x o,funext fun k => by
        by_cases he : k = o
        · subst k; exact Function.update_self _ _ _
        exact (Function.update_of_ne he _ _).trans (h k he)⟩
    obtain ⟨k,hk,hz⟩ := hu
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hk,mem_univ k⟩) ?_))
    exact Matrix.one_apply_ne hz
  intro i
  have hh (k) (hk : k ∈ univ.erase o) :
      (1 : Matrix (A k) (A k) K) (y k) ((grid A).ix k (Function.update y o i)) = 1 := by
    change (1 : Matrix (A k) (A k) K) (y k) (Function.update y o i k) = 1
    rw [Function.update_of_ne (mem_erase.mp hk).1,Matrix.one_apply_eq]
  rw [prod_eq_one hh,mul_one]
  simp [grid,unfoldLeg]

omit [∀ i, Fintype (A i)] [∀ i,DecidableEq (A i)] in
theorem hit_grid {a x : ∀ i,A i} (hr : rest l r = {o}) :
    Hit l r (grid A) a x ↔ x o = a o := by simp [Hit,grid,hr]

omit [∀ i,DecidableEq (A i)] in
theorem flat_grid (hr : rest l r = {o}) (w : (∀ i,A i) → K) (a x : ∀ i,A i)
    (hx : x o = a o) :
    flat l r (grid A) (cut l r (grid A) w a) (x l) (x r) = w x := by
  classical
  unfold flat
  rw [sum_eq_single x]
  · simp [cut,Hit,hr,hx,grid]
  · intro y _ hne
    split
    · rename_i he
      by_cases hh : Hit l r (grid A) a y
      · exact (hne (funext fun i => by
          rcases cover_rest l r i with rfl|rfl|hi
          · exact he.1
          · exact he.2
          exact (hh i hi).trans (((hit_grid hr).mpr hx) i hi).symm)).elim
      simp [cut,hh]
    rfl
  · simp

variable [Fintype I]

theorem flat_reuse (h : l ≠ r) (hr : rest l r = {o})
    (hf : Flat (unfoldLeg o c)) (hc : Full (unfoldLeg o c))
    (x : ∀ i,A i) : Reuse l r (grid A) c k x := by
  rintro ⟨j,y⟩
  obtain ⟨w,hw⟩ := copy hf hc j (y o) (x o)
  have he (z : ∀ i,A i) : mix c w z =
      if x o = z o then c j (Function.update z o (y o)) else 0 := by
    simpa only [mix,col,unfoldLeg,Function.update_eq_self] using hw z (z o)
  refine ⟨w,fun e hn _ => ?_,?_⟩
  · apply (hit_grid hr).mpr
    by_contra hne
    simp [he,Ne.symm hne] at hn
  funext u v
  obtain ⟨z,hl,hR,hz⟩ := replaceTwo h x u v
  have ho : o ∈ rest l r := by simp [hr]
  have hne := mem_erase.mp (show o ∈ (univ.erase l).erase r from ho)
  have hlo := (mem_erase.mp hne.2).1
  unfold pool sectionMatrix
  rw [← hl,← hR,flat_grid hr _ x z (hz o ho),he,ite_eq_left (hz o ho).symm]
  have hu := flat_grid hr (c j) y (Function.update z o (y o)) (by simp)
  rw [Function.update_of_ne hlo.symm,Function.update_of_ne hne.1.symm] at hu
  exact hu.symm

#print axioms flat_reuse

variable {F J : Type} [Fintype F] {B : L → Type} [∀ i,Fintype (B i)]
    [∀ i,DecidableEq (B i)] {s : Chart F B} {d : J → F → K} {q : ∀ i,Law (B i)}

theorem flat_product (h : l ≠ r) (hr : rest l r = {o})
    (hf : Flat (unfoldLeg o c)) (ht : Balanced (grid A) c p)
    (ho : ∀ i, 0 < (p o).w i) (hp : ∀ i, 0 < (p r).w i)
    (hq : ∀ i, 0 < (q l).w i) (hs : Balanced s d q) :
    Balanced ((grid A).prod s) (times c d) (paired p q) := by
  choose k hk hm using fun i => refine_order (p i).w
  exact reuse_product h hk (hm l) (hm r) ht (flat_reuse h hr hf (leg_full o ho ht)) hp hq hs

#print axioms flat_product
end
end SmithMixed.Flag.Joint.Biased
