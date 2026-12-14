import SmithInsideDefect

/-! The two-term case at arbitrary degree. Below total light mass one,
impose a sufficient spread bound only on the partner laws. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

theorem rank_low {r : Law Bit}
    (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hr : r.w 0 ≤ r.w 1) (h0 : 0 < r.w 0) (ht : ∑ l, (p l).w 0 = 2*r.w 0)
    (hq : ∀ l, Endpoint q r l) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  by_cases hf : ∃ i, (p i).w 0 = (p i).w 1
  · obtain ⟨i,hi⟩ := hf
    exact either_product (Or.inl (forced h i hi hp hl)) hs
  have hu (i) := lt_of_le_of_ne (hl i) (fun hi => hf ⟨i,hi⟩)
  have hm (l) : (p l).w 0 ≤ r.w 0 := by
    have hh := polygon h l (hl l)
    rw [← add_sum_erase _ (fun j => (p j).w 0) (mem_univ l)] at ht
    linarith only [ht,hh]
  by_cases hx : ∃ i, x i 1 = 0
  · obtain ⟨i,hi⟩ := hx
    exact defect h hp hu i hi hr (hm i) (fun l _ => (hq l).1) hs
  by_cases hy : ∃ i, y i 1 = 0
  · obtain ⟨i,hi⟩ := hy
    rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _] at h ⊢
    exact defect h hp hu i hi hr (hm i) (fun l _ => (hq l).1) hs
  exact singleton h hl hr h0 ht
    (fun _ _ hj => minor h hp (fun l he => hx ⟨l,he⟩) (fun l he => hy ⟨l,he⟩) hj)
    (fun i _ _ => Or.inl (hq i)) hs

theorem rank_product [Nonempty L]
    (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hq : (∑ l, (p l).w 0) < 1 → ∀ l i j,
      (∑ k, (p k).w 0) * (q l).w i ≤ (2 - ∑ k, (p k).w 0) * (q l).w j)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  rcases le_or_gt 1 (∑ k, (p k).w 0) with ht|ht
  · exact automatic_product h hp hl ht hs
  let m := (∑ k, (p k).w 0)/2
  have hm : 0 < m := half_pos (sum_pos (fun l _ => hp l 0) univ_nonempty)
  have hm' : m < 1-m := by unfold m; linarith only [ht]
  let r := light m hm.le (by linarith only [hm,hm'])
  have ht' : ∑ l, (p l).w 0 = 2*r.w 0 := by change _ = 2*m; unfold m; ring
  refine rank_low (r:=r) h hp hl hm'.le hm ht' ?_ hs
  intro l
  have he : Separated r (q l) := by
    intro i j
    change m * (q l).w i ≤ (1-m) * (q l).w j
    unfold m
    linarith only [hq ht l i j]
  refine ⟨he,?_⟩
  intro j
  obtain ⟨i,hi⟩ : ∃ i, 0 < (q l).w i := by
    by_contra! hz
    have hh := sum_nonpos (s:=univ) (fun i _ => hz i)
    linarith only [(q l).total,hh]
  exact pos_of_mul_pos_right ((mul_pos hm hi).trans_le (he i j)) (r.nn 1)

#print axioms rank_low
#print axioms rank_product
end
end SmithMixed.Flag.Joint.Inside
