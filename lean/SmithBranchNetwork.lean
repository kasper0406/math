import SmithBranchSite

/-! Certified products with binary branching and arbitrary mixed bases. -/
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

def BinaryProfile (owner : Half E → V) (r : E → ℕ) (p : ∀ e, Law (Fin (r e))) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    (Fintype.card (Ends owner x) = 3 ∧ ∀ l : Ends owner x, r l.val.1 = 2 ∧
      ∀ i j, (p l.val.1).w i = (p l.val.1).w j)

variable [IsAlgClosed (Residue v)]

omit [Fintype V] in
theorem binary_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : BinaryProfile owner r p) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases hb x with he | ⟨h3,hr⟩
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  exact binary_site v h3 (fun l => (hr l).1) (fun l => (hr l).2) (ht.balance x) (hu.balance x)

theorem certified_add_binary (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hl : BinaryProfile owner r p) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (binary_test v ht hu hl)

#print axioms binary_test
#print axioms certified_add_binary
end
end SmithGauge
