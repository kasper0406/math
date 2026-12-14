import SmithWordShape

/-! No tableau enumeration is required in the remaining input. It is
enough to find nonzero signed evaluations with the prescribed regular slots. -/
namespace SmithMixed.Flag.Joint
open Price Finset Filter Topology BlockWord
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

/-- The degree, a bound on missed slots, and one nonzero evaluation on
each sufficiently large multiple. The one-sided bound may vary by leg. -/
def ColumnDetection (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∃ (d : ℕ) (B : L → ℕ), 0 < d ∧ ∀ᶠ n : ℕ in atTop, d ∣ n →
    ∃ (j : Word n I) (G : L → Subgroup (Slots n)) (x : ∀ l, Word n (A l)),
      pairing (tensorChart n t) (tensorCoeff n c j)
        (fun l => alternant K (G l) (x l)) ≠ 0 ∧
      ∀ l, Diagram (p l) (B l) (x l) (G l)

omit [DecidableEq L] in
theorem ColumnDetection.signed (h : ColumnDetection t c p) (hr : Rational p)
    (hp : ∀ l i, 0 < (p l).w i) : SignedDetection t c p := by
  obtain ⟨M,m,hM,hm,hq,hs,_⟩ := denominator p hr hp
  obtain ⟨d,B,hd,he⟩ := h
  refine ⟨d,hd,fun r hpos hlt => ?_⟩
  filter_upwards [he,eventually_all.mpr fun l =>
    eventual_diagram (B l) hpos hlt (hp l) hM (hm l) (hq l) (hs l)] with n hn hw
  intro hdiv
  obtain ⟨j,G,x,hx,hg⟩ := hn hdiv
  exact ⟨j,G,x,hx,fun l => hw l _ _ (hg l)⟩

def RationalColumns (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → ColumnDetection t c p

theorem RationalColumns.alternants (h : RationalColumns K L) : RationalAlternants K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).signed hr hp

theorem RationalColumns.detection (h : RationalColumns K L) : RationalDetection K L :=
  h.alternants.detection

#print axioms ColumnDetection.signed
#print axioms RationalColumns.detection
end
end SmithMixed.Flag.Joint
