import SmithInsideAllocate
import SmithInsidePrice

/-! A rank-two decomposition with a unique largest light probability.
The second tensor and the adapted changes of mixed coordinates are unrestricted. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

private def coin (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) : Law Bit where
  w := ![t,1-t]
  nn := by
    intro i
    fin_cases i
    · exact h.1
    exact sub_nonneg.mpr h.2
  total := by simp [Fin.sum_univ_two]

def Weighted (x y : L → Bit → K) (p : L → Law Bit) :=
  ∃ o, x o 1 = 0 ∧ 0 < (p o).w 0 ∧ (p o).w 0 < (p o).w 1 ∧ Budget p o ∧
    (∀ l, (p l).w 0 ≤ (p o).w 0) ∧ (∀ l, Good (p l) (x l) (y l)) ∧
    ∀ l, l ≠ o → Good (p l) (y l) (x l)

theorem weighted_product (h : Weighted x y p) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  obtain ⟨o,ho,ha,hu,ht,hm,hxy,hyx⟩ := h
  obtain ⟨X,Y,hX,hY,hxt,hyt,hat,hc⟩ := allocate ha hu hm ht
  intro W hw
  apply carries_iff.mpr
  intro f b hb
  choose P Q hp hk hq h1 using fun l => Skew.split (hw l) (hxy l) (f l)
  have rev (l) : ∃ R S : Probe (B l) K, Works (W l) (f l) (q l) (y l) R ∧
      R.line (W l) (x l) = 0 ∧ Works (W l) (f l) (q l) (x l) S ∧
      (if l=o then (p l).w 1 else (p l).w 0)*R.fee (q l) +
      (if l=o then (p l).w 0 else (p l).w 1)*S.fee (q l) ≤ ((p l).prod (q l)).mean (f l) := by
    by_cases hl : l=o
    · subst l
      obtain ⟨S,R,hs',hr,hk',ht'⟩ := Skew.pivot (hw o) (hxy o) ho (f o)
      refine ⟨R,S,hr,hk',hs',?_⟩
      rw [ite_eq_left rfl,ite_eq_left rfl,add_comm]
      exact ht'
    simp only [ite_eq_right hl]
    exact Skew.split (hw l) (hyx l hl) (f l)
  choose R S hr hj hv h2 using rev
  have hx := charge (p:=fun l => coin (X l) (hX l)) P S hp hk hv hxt hs hb
  rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _] at hb
  have hy := charge (p:=fun l => coin (Y l) (hY l)) R Q hr hj hq hyt hs hb
  have hz : 0 ≤ 1 - (p o).w 0 := by linarith only [Wide.bit_total (p o),ha,hu]
  have hw' := price_bound (P:=fun l => (P l).fee (q l)) (Q:=fun l => (Q l).fee (q l))
    (R:=fun l => (R l).fee (q l)) (S:=fun l => (S l).fee (q l))
    (E:=fun l => ((p l).prod (q l)).mean (f l)) ha hu hm hX hat hc h1 h2
  have hsum : (p o).w 0 * b + (1 - (p o).w 0) * b ≤ ∑ l, (paired p q l).mean (f l) :=
    (add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hz)).trans hw'
  linarith only [hsum]

#print axioms weighted_product
end
end SmithMixed.Flag.Joint.Inside
