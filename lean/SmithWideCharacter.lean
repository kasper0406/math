import SmithWideTree

/-! On the polygon equality, balance of a single tensor can be checked
using only the central two-leg determinants and one corner. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

variable [Fintype I]

theorem of_pairs (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : 0 < (p o).w 0) (ha : PairsAt c o (p o)) :
    Balanced (grid (fun _ : L => Bit)) c p := by
  let s : Chart Unit (fun _ : L => Unit) := ⟨fun _ _ => (),fun _ => 0⟩
  let d : Unit → Unit → K := fun _ _ => 1
  let q : L → Law Unit := fun _ => ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  have hs : Balanced s d q := by
    intro W hw
    apply carries_iff.mpr
    intro z b hb
    have hh (l) : W l () () ≠ 0 := by
      simpa using (hw l).1
    have he : act s (d ()) W (fun _ => ()) ≠ 0 := by
      have hu : ∏ l, W l () () ≠ 0 := prod_ne_zero_iff.mpr fun l _ => hh l
      simpa [act,s,d] using hu
    simpa [Law.mean,q] using hb (fun _ => ()) (active.mpr ⟨(),he⟩)
  have ht' := product ht ho (by intro i; fin_cases i; exact hp; exact hp.trans_le ho)
    ha (fun _ => by exact zero_lt_one : ∀ i, 0 < (q o).w i) hs
  intro M hm
  let W (l : L) := M l ⊗ₖ (1 : Matrix Unit Unit K)
  apply carries_iff.mpr
  intro z b hb
  have hh : b ≤ ∑ l, (paired p q l).mean (fun i => z l i.1) := by
    apply (ht' W (fun l => Skew.raise (q l) (M l) (hm l))).test
    intro e he
    obtain ⟨⟨j,u⟩,hj⟩ := active.mp he
    apply hb
    apply active.mpr
    refine ⟨j,?_⟩
    simpa [W,act,times,d,s,Chart.prod,Fintype.sum_prod_type] using hj
  simpa [paired,Law.prod_mean,Law.mean_const] using hh

theorem characterization {c : Unit → (L → Bit) → K}
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1) (hp : ∀ l, 0 < (p l).w 0) :
    Balanced (grid (fun _ : L => Bit)) c p ↔
      ∀ j, o ≠ j → (Square (panel o j c) ()).det ≠ 0 ∧
        ((p o).w 0 < (p o).w 1 → panel o j c () 1 1 ≠ 0) := by
  constructor
  · intro h j hj
    refine ⟨single_det (row h ht ho hj (hp j)),fun hl => ?_⟩
    obtain ⟨i,hi⟩ := corner h ht hj hl
    cases i
    exact hi
  intro h
  refine of_pairs ht ho (hp o) (fun j hj => ?_)
  exact stable ho ⟨(),(h j hj).1⟩ (fun hl => ⟨(),(h j hj).2 hl⟩)

#print axioms of_pairs
#print axioms characterization
end
end SmithMixed.Flag.Joint.Wide
