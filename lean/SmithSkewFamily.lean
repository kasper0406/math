import SmithSkewRepeated

/-! Any passive mixture with the stated two-summand certificate
suffices. A proportional family can inherit singleton balance. -/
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

variable {I : Type} [Fintype I] {c : I → (L → Bit) → K}

def Certificate (c : I → (L → Bit) → K) (p : L → Law Bit) :=
  ∃ (x y : L → Bit → K) (w : I → K), Biased.mix c w = pair x y () ∧ Either x y p

theorem family (h : Certificate c p) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  obtain ⟨x,y,w,hw,hcase⟩ := h
  have ht := either_product hcase hs
  intro W hm
  apply carries_iff.mpr
  intro f b hb
  refine (ht W hm).test f b ?_
  intro e he
  obtain ⟨⟨j,k⟩,hj⟩ := active.mp he
  apply hb
  apply Biased.active_mix (u:=w) (j:=k)
  rw [hw]
  exact hj

theorem proportional (ht : Balanced (grid (fun _ : L => Bit)) c p)
    (o : L) (ho : (p o).w 0 = (p o).w 1)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (a : I → K) (ha : ∃ j, a j ≠ 0) (hc : ∀ j e, c j e = a j * pair x y () e) :
    Certificate c p := by
  classical
  have hu : Balanced (grid (fun _ : L => Bit)) (pair x y) p := by
    intro W hm
    apply carries_iff.mpr
    intro f b hb
    refine (ht W hm).test f b ?_
    intro e he
    obtain ⟨j,hj⟩ := active.mp he
    simp only [act,hc,mul_assoc,← Finset.mul_sum] at hj
    exact hb e (active.mpr ⟨(),(mul_ne_zero_iff.mp hj).2⟩)
  obtain ⟨j,hj⟩ := ha
  refine ⟨x,y,(fun i => if j=i then (a j)⁻¹ else 0),?_,Or.inl (forced hu o ho hp hl)⟩
  ext e
  simp [Biased.mix,ite_mul,hc,hj]

#print axioms family
#print axioms proportional
end
end SmithMixed.Flag.Joint.Skew
