import SmithInsideEdge

/-! A complete graph of usable two-leg sections suffices everywhere
in the polygon with total light mass at most one. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit} [Fintype I]

def Endpoint (q : ∀ l, Law (B l)) (r : Law Bit) (o : L) :=
  Separated r (q o) ∧ ∀ i, 0 < (q o).w i

theorem complete (hord : r.w 0 ≤ r.w 1) (hr : 0 < r.w 0)
    (ht : ∑ l, (p l).w 0 = 2*r.w 0) (hm : ∀ l, (p l).w 0 ≤ r.w 0)
    (hpair : ∀ o j, o ≠ j → Stable (panel o j c) r r)
    (hq : ∀ o j, o ≠ j → Endpoint q r o ∨ Endpoint q r j)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  apply of_order (fun l => Bridge.key Fin.val (q l))
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  simp only [paired,Law.prod_mean]
  refine pair_mean hm ht hr _ ?_
  intro o j hj
  rcases hq o j hj with h|h
  · have hh := edge hj (hpair o j hj) h.1 h.2 hord hr hs hM hb
    simpa only [Law.prod_mean] using hh
  have hh := edge hj.symm (hpair j o hj.symm) h.1 h.2 hord hr hs hM hb
  have hrest : rest o j = rest j o := by ext i; simp only [rest,mem_erase]; tauto
  rw [hrest,add_comm (r.mean _) (r.mean _)]
  simpa only [Law.prod_mean] using hh

theorem dense_sections (hord : r.w 0 ≤ r.w 1) (hr : 0 < r.w 0)
    (ht : ∑ l, (p l).w 0 = 2*r.w 0) (hm : ∀ l, (p l).w 0 ≤ r.w 0)
    (hpair : ∀ o j, o ≠ j → ∃ i,(Square (panel o j c) i).det ≠ 0)
    (hcorner : r.w 0 < r.w 1 → ∀ o j, o ≠ j → ∃ i, panel o j c i 1 1 ≠ 0)
    (hq : ∀ o j, o ≠ j → Endpoint q r o ∨ Endpoint q r j)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) :=
  complete hord hr ht hm (fun o j hj =>
    stable hord (hpair o j hj) (fun h => hcorner h o j hj)) hq hs

theorem singleton {c : Unit → (L → Bit) → K}
    (h : Balanced (grid (fun _ : L => Bit)) c p)
    (hl : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hord : r.w 0 ≤ r.w 1) (hr : 0 < r.w 0) (ht : ∑ l, (p l).w 0 = 2*r.w 0)
    (hpair : ∀ o j, o ≠ j → (Square (panel o j c) ()).det ≠ 0)
    (hq : ∀ o j, o ≠ j → Endpoint q r o ∨ Endpoint q r j)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  have hm (l) : (p l).w 0 ≤ r.w 0 := by
    have hh := polygon h l (hl l)
    rw [← add_sum_erase _ (fun j => (p j).w 0) (mem_univ l)] at ht
    linarith only [ht,hh]
  refine dense_sections hord hr ht hm (fun o j hj => ⟨(),hpair o j hj⟩) ?_ hq hs
  intro hu o j hj
  have hh : ∑ l, (p l).w 0 < 1 := by linarith only [hu,ht,bit_total r]
  obtain ⟨i,e,hi,he⟩ := Skew.face h (fun _ => 1) (fun _ => (block_identity _).adapted) _ hh
  rw [← record hj _ (fun _ _ => rfl) (fun k _ => he k (mem_univ k)),he o (mem_univ _),
    he j (mem_univ _)] at hi
  refine ⟨i,?_⟩
  simpa [value,Matrix.one_apply] using hi

#print axioms complete
#print axioms dense_sections
#print axioms singleton
end
end SmithMixed.Flag.Joint.Inside
