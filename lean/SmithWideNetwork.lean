import SmithWidePassive

/-! Add binary branches on the polygon equality to the previous
family of mixed profiles. -/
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

def Polygon {L P : Type} [Fintype L] [DecidableEq L]
    (r : L → ℕ) (T : Slot P r → Residue v) (p : ∀ l, Law (Fin (r l))) : Prop :=
  ∃ (hr : r = fun _ => 2),
    let f : L → Law Bit := Eq.mp (congrArg (fun s : L → ℕ => ∀ l, Law (Fin (s l))) hr) p
    let W := Eq.mp (congrArg (fun s : L → ℕ => Slot P s → Residue v) hr) T
    ∃ o, Joint.Wide.Star f o ∧ (f o).w 0 ≤ (f o).w 1 ∧ Joint.Wide.Leaves o (siteFamily v W)

theorem polygon_of_single {L P : Type} [Fintype L] [DecidableEq L] [Subsingleton P]
    (T : Slot P (fun _ : L => 2) → Residue v) (p : L → Law Bit)
    (o : L) (ht : Joint.Wide.Star p o) (ho : (p o).w 0 ≤ (p o).w 1) :
    Polygon v (fun _ : L => 2) T p :=
  ⟨rfl,o,ht,ho,fun _ _ => Or.inr (Joint.Wide.thin_of_one _)⟩

theorem polygon_site {L P Q : Type} [Fintype L] [DecidableEq L] [Fintype P]
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    (hb : Polygon v r T p) (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  obtain ⟨hr,h⟩ := hb
  subst r
  change ∃ o, Joint.Wide.Star p o ∧ (p o).w 0 ≤ (p o).w 1 ∧
    Joint.Wide.Leaves o (siteFamily v T) at h
  obtain ⟨o,he,ho,hl⟩ := h
  exact site_product v (Joint.Wide.passive (site_balanced v ht) he ho (fun i => hp i 0) hl
    (hq o) (site_balanced v hu))

def WideProfile (owner : Half E → V) (r : E → ℕ)
    (T : Tables v.valuationSubring owner r P) (p : ∀ e, Law (Fin (r e))) :=
  ∀ x, Fintype.card (Ends owner x) ≤ 2 ∨
    OneBias (fun l : Ends owner x => r l.val.1) (fun l => p l.val.1) ∨
    Polygon v (Width owner r x) (residueTable v (T x)) (fun l => p l.val.1) ∨
    TwoTerms v (Width owner r x) (residueTable v (T x)) (fun l => p l.val.1)

variable [IsAlgClosed (Residue v)]

omit [Fintype V] in
theorem wide_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : WideProfile v owner r T p) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases hb x with he | h3 | h4 | h2
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  · exact one_bias_site v h3 (ht.balance x) (hu.balance x)
  · exact polygon_site v h4 hp hq (ht.balance x) (hu.balance x)
  exact skew_site v h2 (hu.balance x)

theorem certified_add_wide (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hl : WideProfile v owner r T p) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (wide_test v ht hu hl)

#print axioms polygon_of_single
#print axioms polygon_site
#print axioms wide_test
#print axioms certified_add_wide
end
end SmithGauge
