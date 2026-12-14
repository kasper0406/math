import SmithWideMatrix

/-! Any single binary tensor, of any rank, on a polygon equality
satisfies the full mixed-basis product theorem. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

theorem corner (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (hj : o ≠ j) (ho : (p o).w 0 < (p o).w 1) :
    ∃ i, panel o j c i 1 1 ≠ 0 := by
  have hh : ∑ l, (p l).w 0 < 1 := by
    rw [← add_sum_erase _ (fun l => (p l).w 0) (mem_univ o),← show _ = _ from ht]
    linarith only [ho,bit_total (p o)]
  obtain ⟨i,e,hi,he⟩ := Skew.face h (fun _ => 1) (fun _ => (block_identity _).adapted) _ hh
  rw [← record hj _ (fun _ _ => rfl) (fun k _ => he k (mem_univ k)),he o (mem_univ _),
    he j (mem_univ _)] at hi
  refine ⟨i,?_⟩
  simpa [value,Matrix.one_apply] using hi

theorem single_pairs {c : Unit → (L → Bit) → K} (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : ∀ l, 0 < (p l).w 0) : PairsAt c o (p o) := by
  intro j hj
  exact stable ho ⟨(),single_det (row h ht ho hj (hp j))⟩ (corner h ht hj)

theorem single {c : Unit → (L → Bit) → K}
    (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hp : ∀ l, 0 < (p l).w 0) (hq : ∀ i, 0 < (q o).w i) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) :=
  product ht ho (by intro i; fin_cases i; exact hp o; exact (hp o).trans_le ho)
    (single_pairs h ht ho hp) hq hs

#print axioms corner
#print axioms single_pairs
#print axioms single
end
end SmithMixed.Flag.Joint.Wide
