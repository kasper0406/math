import SmithBiasNetwork
import SmithSkewFamily

/-! A two-summand certificate on binary branches of any degree. -/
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

def TwoTerms {L P : Type} [Fintype L] [DecidableEq L] [Fintype P]
    (r : L → ℕ) (T : Slot P r → Residue v) (p : ∀ l, Law (Fin (r l))) : Prop :=
  ∃ (hr : r = fun _ => 2),
    let f : L → Law Bit := Eq.mp (congrArg (fun s : L → ℕ => ∀ l, Law (Fin (s l))) hr) p
    let W := Eq.mp (congrArg (fun s : L → ℕ => Slot P s → Residue v) hr) T
    Joint.Skew.Certificate (siteFamily v W) f

theorem skew_site {L P Q : Type} [Fintype L] [DecidableEq L] [Fintype P]
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    (hb : TwoTerms v r T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  obtain ⟨hr,h⟩ := hb
  subst r
  change Joint.Skew.Certificate (siteFamily v T) p at h
  exact site_product v (Joint.Skew.family h (site_balanced v hu))

def SkewProfile (owner : Half E → V) (r : E → ℕ)
    (T : Tables v.valuationSubring owner r P) (p : ∀ e, Law (Fin (r e))) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    OneBias (fun l : Ends owner x => r l.val.1) (fun l => p l.val.1) ∨
    TwoTerms v (Width owner r x) (residueTable v (T x)) (fun l => p l.val.1)

variable [IsAlgClosed (Residue v)]

omit [Fintype V] in
theorem skew_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : SkewProfile v owner r T p) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases hb x with he | h3 | h2
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  · exact one_bias_site v h3 (ht.balance x) (hu.balance x)
  exact skew_site v h2 (hu.balance x)

theorem certified_add_skew (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hl : SkewProfile v owner r T p) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (skew_test v ht hu hl)

#print axioms skew_site
#print axioms skew_test
#print axioms certified_add_skew
end
end SmithGauge
