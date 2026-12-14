import SmithSkewFlex

/-! A light-supported factor and two equal maximal light weights
permit two global readings at complementary probabilities. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}


def Tied (x y : L → Bit → K) (p : L → Law Bit) :=
  ∃ o j : L, o ≠ j ∧ x o 1 = 0 ∧ (p j).w 0 = (p o).w 0 ∧
    ∀ l, Good (p l) (x l) (y l) ∧ (p l).w 0 ≤ (p o).w 0 ∧
      ((p l).w 0 < (p o).w 0 → Good (p l) (y l) (x l))

theorem tied_product (ht : Tied x y p) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  obtain ⟨o,j,hne,hx,hj,hg⟩ := ht
  have he (l) : (p l).w 0 + (p l).w 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (p l).total
  let a := (p o).w 0
  have ha : 1 - a = (p o).w 1 := by unfold a; linarith only [he o]
  intro W hw
  apply carries_iff.mpr
  intro f b hb
  have hh (l : L) : ∃ P Q : Probe (B l) K,
      Works (W l) (f l) (q l) (x l) P ∧ Works (W l) (f l) (q l) (y l) Q ∧
      (l=j → P.line (W l) (y l) = 0) ∧ (l=o → Q.line (W l) (x l) = 0) ∧
      a * P.fee (q l) + (1-a) * Q.fee (q l) ≤ ((p l).prod (q l)).mean (f l) := by
    by_cases h : l=o
    · subst l
      obtain ⟨P,Q,hp,hq,hk,hf⟩ := pivot (hw o) (hg o).1 hx (f o)
      exact ⟨P,Q,hp,hq,fun h => (hne h).elim,fun _ => hk,by rw [ha]; exact hf⟩
    by_cases h' : l=j
    · subst l
      obtain ⟨P,Q,hp,hk,hq,hf⟩ := split (hw j) (hg j).1 (f j)
      rw [hj,show (p j).w 1 = 1 - a by unfold a; linarith only [hj,he j]] at hf
      exact ⟨P,Q,hp,hq,fun _ => hk,fun h' => (h h').elim,hf⟩
    obtain ⟨hl,hm,hr⟩ := hg l
    have hu : a ≤ (p l).w 1 := by
      unfold a
      linarith only [hm,he l,he o,(hg o).1.2.2]
    obtain ⟨P,Q,hp,hq,hf⟩ := flexible (hw l) hl (f l) a hm hu hr
    exact ⟨P,Q,hp,hq,fun h0 => (h' h0).elim,fun h0 => (h h0).elim,hf⟩
  choose P Q hp hq hx' hy' hf using hh
  have hr := fee P hp ⟨j,hx' j rfl⟩ hs hb
  rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _] at hb
  have ht' := fee Q hq ⟨o,hy' o rfl⟩ hs hb
  have hv := sum_le_sum (s:=univ) (fun l _ => hf l)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hv
  have hi : 0 ≤ 1 - a := ha.symm ▸ (p o).nn 1
  refine le_trans ?_ hv
  exact (show b = a*b+(1-a)*b by ring).trans_le (add_le_add
    (mul_le_mul_of_nonneg_left hr ((p o).nn 0)) (mul_le_mul_of_nonneg_left ht' hi))

#print axioms tied_product
end
end SmithMixed.Flag.Joint.Skew
