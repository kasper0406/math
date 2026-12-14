import SmithBiasedHigh

/-! A binary trivalent family with one biased leg and two fair legs.
The partner is allowed arbitrary dimensions and nonuniform probabilities. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open Branch Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
    {p : Arm → Law Bit}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

theorem minor_high (a : E → K) :
    minor t a 1 ![1,0,0] ![1,0,1] = (row t a 1).det := by
  have he (i j : Bit) : Function.update (![1,0,j] : Label) 1 i = ![1,i,j] := by
    funext l; fin_cases l <;> simp
  simp only [minor,atBit,he,Branch.row,det_fin_two,Matrix.of_apply]
  ring

theorem general_position [IsAlgClosed K] (hp : Skew p) (ht : Balanced t c p)
    {x y : Label} {w : I → K} (hw : minor t (blend c w) 0 x y ≠ 0) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  obtain ⟨u,hu⟩ := wide hp ht
  rw [← minor_high] at hu
  obtain ⟨z,h0,h1⟩ := ((keeps (t := t) (c := c) 0 x y w u (Or.inl hw)).and
    (keeps (t := t) (c := c) 1 ![1,0,0] ![1,0,1] w u (Or.inr hu))).exists
  rw [minor_high] at h1
  exact rich hp ht _ h1 (minor_rich _ _ _ _ h0) hs

theorem binary [IsAlgClosed K] {C : I → Label → K}
    (hp : Skew p) (ht : Balanced cube C p)
    (hq : ∀ i,0 < (q 1).w i) (hs : Balanced s d q) :
    Balanced (cube.prod s) (times C d) (paired p q) := by
  by_cases he : ∃ (x y : Label) (w : I → K), minor cube (blend C w) 0 x y ≠ 0
  · obtain ⟨x,y,w,hw⟩ := he
    exact general_position hp ht hw hs
  push Not at he
  have hf : Flat (unfoldLeg 0 C) := by
    intro w x y i j
    have hh := he x y w
    simp only [minor,atBit,cube_id,sub_eq_zero] at hh
    have hc (z : Label) (u : Bit) :
        col (unfoldLeg 0 C) w z u = blend C w (Function.update z 0 u) := rfl
    simp only [hc]
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm
  have h : Bridge.rest (1:Arm) 2 = {0} := by decide
  exact flat_product (by decide : (1:Arm) ≠ 2) h hf ht
    (by intro i; fin_cases i; exact hp.low; exact hp.low.trans hp.lt)
    (by intro i; rw [hp.right]; norm_num [fair,uniform,Bit]) hq hs

#print axioms general_position
#print axioms binary
end
end SmithMixed.Flag.Joint.Biased

namespace SmithGauge
open Price SmithMixed.Flag SmithMixed.Flag.Joint.Branch
open scoped NNReal
noncomputable section

variable {K P Q : Type} [Field K] (v : Valuation K ℝ≥0) [IsAlgClosed (Residue v)]
    [Fintype P] {s : Arm → ℕ} {T : Slot P (fun _ : Arm => 2) → Residue v}
    {U : Slot Q s → Residue v} {p : Arm → Law Bit} {q : ∀ l,Law (Fin (s l))}

theorem biased_binary_site (hp : Joint.Biased.Skew p) (ht : Balanced v T p)
    (hq : ∀ i,0 < (q 1).w i) (hu : Balanced v U q) :
    Balanced v (joinTable (fun _ => 2) s T U) (fun l => joinLaw (p l) (q l)) :=
  site_product v (Joint.Biased.binary hp (site_balanced v ht) hq (site_balanced v hu))

#print axioms biased_binary_site
end
end SmithGauge
