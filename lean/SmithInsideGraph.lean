import SmithInsidePair

/-! Complete or sparse graphs of two-leg sections as checkable site certificates. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit} [Fintype I]

def Graph (p : L → Law Bit) (q : ∀ l, Law (B l)) (c : I → (L → Bit) → K) :=
  (∃ r : Law Bit, r.w 0 ≤ r.w 1 ∧ 0 < r.w 0 ∧
    (∑ l, (p l).w 0) = 2*r.w 0 ∧ (∀ l, (p l).w 0 ≤ r.w 0) ∧
    (∀ o j, o ≠ j → Stable (panel o j c) r r) ∧
    (∀ o j, o ≠ j → Endpoint q r o ∨ Endpoint q r j)) ∨
  (∃ (T : Type) (_ : Fintype T) (w : Law T) (X Y : T → L) (R : T → Law Bit),
    Degrees p w X Y R ∧ (∀ t, X t ≠ Y t) ∧
    (∀ t, (R t).w 0 ≤ (R t).w 1) ∧ (∀ t, 0 < (R t).w 0) ∧
    (∀ t, Stable (panel (X t) (Y t) c) (R t) (R t)) ∧
    (∀ t, Endpoint q (R t) (X t)))

theorem graph (h : Graph p q c) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  rcases h with ⟨r,ho,hr,ht,hm,hw,hq⟩|⟨T,_,w,X,Y,R,hd,hn,ho,hr,hw,hq⟩
  · exact complete ho hr ht hm hw hq hs
  exact flow w X Y R hd hn ho hr hw hq hs

#print axioms graph
end
end SmithMixed.Flag.Joint.Inside
