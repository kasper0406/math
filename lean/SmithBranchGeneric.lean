import SmithBranchMinor

/-! A different passive mixture may certify each of the three legs.
Over an infinite field one mixture preserves all the chosen minors. -/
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

open Polynomial Filter

theorem keeps [Infinite K] (l : Arm) (x y : Label) (u w : I → K)
    (h : minor t (blend c u) l x y ≠ 0 ∨ minor t (blend c w) l x y ≠ 0) :
    ∀ᶠ z : K in cofinite, minor t (blend c (fun j => (1-z)*u j + z*w j)) l x y ≠ 0 := by
  let f (z : Label) (i : Bit) := (1-X) * C (atBit t (blend c u) l z i) +
    X * C (atBit t (blend c w) l z i)
  let g := f x 0 * f y 1 - f x 1 * f y 0
  have he (z : K) : eval z g = minor t (blend c (fun j => (1-z)*u j + z*w j)) l x y := by
    simp [minor,affine,g,f]
    ring
  have hn : g ≠ 0 := by
    intro hz
    rcases h with hu|hw
    · exact hu (by simpa [hz] using (he 0).symm)
    exact hw (by simpa [hz] using (he 1).symm)
  simp_rw [← he]
  exact Polynomial.eventually_eval_ne_zero_cofinite hn

theorem generic [Infinite K] (x y : Arm → Label)
    (h : ∀ l, ∃ w, minor t (blend c w) l (x l) (y l) ≠ 0) (S : Finset Arm) :
    ∃ w, ∀ l ∈ S, minor t (blend c w) l (x l) (y l) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert l S _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := h l
    have he : ∀ᶠ z : K in cofinite, ∀ i ∈ insert l S,
        minor t (blend c (fun j => (1-z)*u j + z*w j)) i (x i) (y i) ≠ 0 := by
      apply (eventually_all_finset _).mpr
      intro i hi
      apply keeps
      rcases mem_insert.mp hi with rfl|hs
      · exact Or.inr hw
      exact Or.inl (hu i hs)
    obtain ⟨z,hz⟩ := he.exists
    exact ⟨_,hz⟩

theorem binary [IsAlgClosed K] (ht : Balanced t c fair)
    (hr : ∀ l, ∃ (x y : Label) (w : I → K), minor t (blend c w) l x y ≠ 0)
    (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  choose x y w hw using hr
  obtain ⟨u,hu⟩ := generic (t := t) (c := c) x y (fun l => ⟨_,hw l⟩) univ
  exact rich_product ht u (fun l => minor_rich _ _ _ _ (hu l (mem_univ _))) hs

#print axioms generic
#print axioms binary
end
end SmithMixed.Flag.Joint.Branch
