import SmithTensorDescent
import SmithCertifiedAdd

/-! The single-tensor detection input over an algebraically closed field
suffices for the unrestricted join test and additivity of certified
network orbits over a perfect residue field. -/
namespace SmithGauge
open Price SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

section Site
variable {L P Q : Type} [Fintype L] [DecidableEq L] {r s : L → ℕ}
    {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    [Fintype P] [Fintype Q]

theorem balanced_join_detection [PerfectField (Residue v)]
    (hdet : Joint.RationalDetection (AlgebraicClosure (Residue v)) L)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) :=
  site_product v (Joint.perfect_product hdet hp hq (site_balanced v ht) (site_balanced v hu))

end Site

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Law (Fin (r e))} {q : ∀ e, Law (Fin (s e))}
    [PerfectField (Residue v)]

omit [Fintype V] in
theorem detection_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q)
    (hdet : ∀ x, Joint.RationalDetection (AlgebraicClosure (Residue v)) (Ends owner x)) :
    ProductTest v T U p q := by
  intro x
  exact balanced_join_detection v (hdet x)
    (fun l => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1))
    (fun l => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1))
    (ht.balance x) (hu.balance x)

theorem certified_add_detection (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q)
    (hdet : ∀ x, Joint.RationalDetection (AlgebraicClosure (Residue v)) (Ends owner x)) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (detection_test v ht hu hdet)

#print axioms balanced_join_detection
#print axioms detection_test
#print axioms certified_add_detection
end
end SmithGauge
