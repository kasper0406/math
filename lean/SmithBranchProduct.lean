import SmithBranchCorner

/-! The binary uniform tensor product against an arbitrary filtered partner,
and a support criterion with arbitrary passive labels. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

abbrev cube := grid (fun _ : Arm => Bit)

def Good (C : I → Label → K) (g : Arm → Bit → ℝ) :=
  ∀ (z : Arm → Bit → ℝ) (b : ℝ), (∀ x, Exposed cube C g x → b ≤ ∑ l, z l (x l)) →
    b ≤ ∑ l, (fair l).mean (z l)

theorem product (G : Arm → Mat K) (hg : ∀ l, (G l).det ≠ 0)
    (g : Arm → Bit → ℝ) (hgi : ∀ l, Function.Injective (g l))
    (h : Good (post t c G) g) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  classical
  let T (x : Label) : K := if Exposed cube (post t c G) g x then 1 else 0
  have hc : Carries T fair := by
    apply carries_iff.mpr
    intro z b hb
    exact h z b fun x hx => hb x (by simp [T,hx])
  obtain ⟨u,hu,hx⟩ := hc
  refine transport G hg (fun _ _ _ => rfl) (exposed_product (t := cube) (u := u) hu hgi ?_ hs)
  intro x he
  simpa [T] using hx x he

theorem pair_good {C : I → Label → K} (h : ∀ i, Exposed cube C degree (corner i)) :
    Good C degree := by
  intro z b hb
  have h0 := hb _ (h 0)
  have h1 := hb _ (h 1)
  simp [corner,fair,uniform,Law.mean,Arm,Bit,Fin.sum_univ_succ] at h0 h1 ⊢
  linarith

theorem singleton [IsAlgClosed K] [Subsingleton I] (ht : Balanced t c fair) (i : I)
    (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  obtain ⟨G,hg,ha⟩ := thin t (c i)
  have hc : Carries (act t (c i) G) fair := by
    obtain ⟨u,hu,hx⟩ := ht G (fun l => ⟨hg l,fun _ _ _ => le_rfl⟩)
    refine ⟨u,hu,fun x he => ?_⟩
    obtain ⟨j,hj⟩ := active.mp (hx x he)
    exact (Subsingleton.elim j i) ▸ hj
  refine product G hg degree inj (pair_good ?_) hs
  intro j
  exact by_label (i := i) (exposed ha (force ha hc) j)

#print axioms singleton
end
end SmithMixed.Flag.Joint.Branch
