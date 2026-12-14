import SmithBridgeOneSide
import SmithBridgeNetwork

/-! Local certificate when at most two incident widths in the
first factor are nontrivial, with unrestricted second factor. -/
namespace SmithGauge
open Matrix Finset Price SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Law (Fin (r e))} {q : ∀ e, Law (Fin (s e))}

def Thin (owner : Half E → V) (r : E → ℕ) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    ∃ l k : Ends owner x, l ≠ k ∧ ∀ i ∈ Bridge.rest l k, r i.val.1 ≤ 1

omit [Fintype V] in
theorem thin_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : Thin owner r) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases hb x with he | ⟨l,k,hne,hb'⟩
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  have hh (i : Ends owner x) (hi : i ∈ Bridge.rest l k) : Subsingleton (Fin (r i.val.1)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa using hb' i hi)
  exact site_product v (Bridge.one_side_balanced hne hh (hp k) (hq l)
    (site_balanced v (ht.balance x)) (site_balanced v (hu.balance x)))

#print axioms thin_test
end
end SmithGauge
