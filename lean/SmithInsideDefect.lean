import SmithInsideReweight

/-! A zero heavy bit at a central leg permits arbitrary partner laws there. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit}

set_option maxHeartbeats 800000 in
theorem defect (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 < (p l).w 1)
    (o : L) (hx : x o 1 = 0)
    (hr : r.w 0 ≤ r.w 1) (ha : (p o).w 0 ≤ r.w 0)
    (hq : ∀ l, l ≠ o → Separated r (q l)) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  by_cases ht : Repeated p
  · exact tied_product (tied_of_zero h hp hl o hx ht) hs
  let a := (p o).w 0
  have ha0 : 0 < a := hp o 0
  have ha1 : 0 ≤ 1-a := by linarith only [ha,hr,bit_total r]
  have hm := Skew.maximal h hp hl o hx
  have hy := Skew.opposite h hp hl o hx
  have hxy (l) : Good (p l) (x l) (y l) :=
    ⟨independent h l (hp l),Or.inr (hy l),(hl l).le⟩
  let X := fun l => if l=o then (0:ℝ) else (p l).w 0/a
  have hX (l) : 0 ≤ X l := by
    by_cases he : l=o
    · simp [X,he]
    simpa [X,he] using div_nonneg (hp l 0).le ha0.le
  have hY (l) : X l ≤ 1 := by
    by_cases he : l=o
    · simp [X,he]
    simpa [X,he] using (div_le_one ha0).mpr (hm l)
  have hc : 1 ≤ ∑ l, X l := by
    have hu : ∑ l ∈ univ.erase o, X l = (∑ l ∈ univ.erase o, (p l).w 0)/a := by
      rw [div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl fun l hh => by simp [X,(mem_erase.mp hh).1,div_eq_mul_inv]
    rw [← add_sum_erase _ X (mem_univ o),hu,show X o=0 by simp [X],zero_add]
    exact (one_le_div ha0).mpr (polygon h o (hl o).le)
  let G := fun l (i : Bit × B l) => if l=o then toLex (0,((p l).prod (q l)).w i)
    else Bridge.key Fin.val (q l) i
  apply of_order G
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  have probe (l) : ∃ P S R : Probe (B l) K, Works (M l) (z l) (q l) (x l) P ∧
      P.line (M l) (y l) = 0 ∧ Works (M l) (z l) (q l) (x l) S ∧
      Works (M l) (z l) (q l) (y l) R ∧ (l=o → R.line (M l) (x l) = 0) ∧
      a * (X l * P.fee (q l) + (1-X l) * S.fee (q l)) +
      (1-a) * R.fee (q l) ≤ ((p l).prod (q l)).mean (z l) := by
    by_cases he : l=o
    · subst l
      have hw : Adapted ((p o).prod (q o)) (M o) := by
        refine ⟨(hM o).1,fun i j hh => le_of_not_gt fun h' => ?_⟩
        have hn := (hM o).2 i j hh
        simp only [G,ite_eq_left rfl] at hn
        exact hn.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h'⟩))
      obtain ⟨P,_,hP,hK,_⟩ := Skew.split hw (hxy o) (z o)
      obtain ⟨S,R,hS,hR,hJ,hE⟩ := Skew.pivot hw (hxy o) hx (z o)
      refine ⟨P,S,R,hP,hK,hS,hR,fun _ => hJ,?_⟩
      simpa [X,a,show 1-(p o).w 0=(p o).w 1 by linarith only [bit_total (p o)]] using hE
    have hu : x l 1 ≠ 0 := by
      intro hz
      apply ht
      intro i
      by_cases hf : i=o
      · subst i; exact ⟨l,Ne.symm he,Skew.maximal h hp hl l hz o⟩
      exact ⟨o,hf,hm i⟩
    obtain ⟨P,S,R,hP,hK,hS,hR,hE⟩ := leaf (hq l he) (hm l) ha hr (hxy l) hu (hy l)
      (M:=M l) ⟨(hM l).1,fun i j hh => by simpa [G,he] using (hM l).2 i j hh⟩ (z l)
    refine ⟨P,S,R,hP,hK,hS,hR,fun hl' => (he hl').elim,?_⟩
    have heq : a * X l = (p l).w 0 := by simp [X,he,mul_div_cancel₀ _ ha0.ne']
    rw [mul_add,← mul_assoc,heq,← mul_assoc,mul_sub,mul_one,heq]
    exact hE
  choose P S R hP hK hS hR hJ hE using probe
  have hA := charge (p:=fun l => light (X l) (hX l) (hY l)) P S hP hK hS hc hs hb
  rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _] at hb
  have hB := fee R hR ⟨o,hJ o rfl⟩ hs hb
  have hz := sum_le_sum (s:=univ) (fun l _ => hE l)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hz
  have hf : a*b+(1-a)*b ≤ ∑ l, (paired p q l).mean (z l) :=
    (add_le_add (mul_le_mul_of_nonneg_left hA ha0.le) (mul_le_mul_of_nonneg_left hB ha1)).trans hz
  linarith only [hf]

#print axioms defect
end
end SmithMixed.Flag.Joint.Inside
