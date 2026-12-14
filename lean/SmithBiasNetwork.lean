import SmithBranchNetwork
import SmithBiasChart

/-! A trivalent binary vertex can have one biased bond. -/
namespace SmithGauge
open Matrix Finset Price SmithMixed.Flag SmithMixed.Flag.Joint.Branch
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Law (Fin (r e))} {q : ∀ e, Law (Fin (s e))}

/-- The order on the binary bond is part of the certificate. -/
def OneBias {L : Type} (r : L → ℕ) (p : ∀ l, Law (Fin (r l))) : Prop :=
  ∃ (e : Arm ≃ L) (hr : r = fun _ => 2),
    let f : L → Law Bit := Eq.mp (congrArg (fun s : L → ℕ => ∀ l, Law (Fin (s l))) hr) p
    (fun j => f (e j)) = fair ∨ Joint.Biased.Skew (fun j => f (e j))

def BiasProfile (owner : Half E → V) (r : E → ℕ) (p : ∀ e, Law (Fin (r e))) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    OneBias (fun l : Ends owner x => r l.val.1) (fun l => p l.val.1)

variable [IsAlgClosed (Residue v)]

theorem one_bias_site {L P Q : Type} [Fintype L] [DecidableEq L] [Fintype P]
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    (hb : OneBias r p) (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  obtain ⟨e,hr,hf⟩ := hb
  subst r
  have ha := (pull_iff e).mpr (site_balanced v ht)
  have hc := (pull_iff e).mpr (site_balanced v hu)
  apply site_product v
  apply (pull_iff e).mp
  change (fun j => p (e j)) = fair ∨ Joint.Biased.Skew (fun j => p (e j)) at hf
  have hh := Joint.Biased.either_law hf ha hc
  exact hh

omit [Fintype V] in
theorem bias_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : BiasProfile owner r p) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases hb x with he | h3
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  exact one_bias_site v h3 (ht.balance x) (hu.balance x)

theorem certified_add_bias (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hl : BiasProfile owner r p) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (bias_test v ht hu hl)

#print axioms one_bias_site
#print axioms bias_test
#print axioms certified_add_bias
end
end SmithGauge
