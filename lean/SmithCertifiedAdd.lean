import SmithCertifiedProduct
import SmithUniformBondOblique
import SmithDescentGalois

/-! Additivity on complete gauge orbits from two input certificates.
The oblique theorem is unconditional over all residue fields. The
height-bound theorem needs only the algebraically closed uniform product
statement when the residue field is perfect. -/
namespace SmithGauge
open Price Finset SmithMixed
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem gibbs_positive {n : ℕ} {a : ℝ} {d : Fin n → K} {p : Law (Fin n)}
    (hd : ∀ i, d i ≠ 0) (h : Gibbs v a d p) (i : Fin n) : 0 < p.w i := by
  have hw (j : Fin n) : 0 < (v (d j) : ℝ)^a :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd j))) _
  rw [h i]
  exact div_pos (hw i) (sum_pos (fun j _ => hw j) ⟨i,mem_univ i⟩)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Law (Fin (r e))} {q : ∀ e, Law (Fin (s e))}

/-- For each vertex choose a common coordinate order for all physical
labels. Within each label the supported words must be incomparable. -/
def ObliqueSites (T : Tables v.valuationSubring owner r P) : Prop :=
  ∀ x, ∃ g : ∀ l : Ends owner x, Fin (r l.val.1) → ℝ,
    (∀ l, Function.Injective (g l)) ∧ ∀ i y z, residueTable v (T x) (i,y) ≠ 0 →
      residueTable v (T x) (i,z) ≠ 0 → (∀ l, g l (y l) ≤ g l (z l)) → z = y

omit [Fintype V] [∀ x, Fintype (Q x)] in
theorem oblique_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (ho : ObliqueSites v T) : ProductTest v T U p q := by
  intro x
  obtain ⟨g,hi,hx⟩ := ho x
  exact balanced_join_oblique v hi hx (ht.balance x) (hu.balance x)

/-- Every invertible mixed move on the joined bonds is included. Only
the first input needs the extra order hypothesis. -/
theorem certified_add_oblique (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (ho : ObliqueSites v T) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (oblique_test v ht hu ho)

variable {w : ∀ x, Ends owner x → ℝ}

/-- These are auxiliary height weights on the incident legs, common to
the two inputs. They need not equal the powers on the bonds. -/
def HeightBound (T : Tables v.valuationSubring owner r P)
    (p : ∀ e, Law (Fin (r e))) (w : ∀ x, Ends owner x → ℝ) : Prop :=
  ∀ x y, residueTable v (T x) y ≠ 0 →
    height (fun l : Ends owner x => p l.val.1) (w x) y.2 ≤
      target (fun l : Ends owner x => p l.val.1) (w x)

omit [Fintype V] in
theorem height_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hw : ∀ x l, 0 < w x l)
    (hT : HeightBound v T p w) (hU : HeightBound v U q w)
    (hprod : ∀ x, Flag.UniformProduct (Residue v) (Ends owner x)) :
    ProductTest v T U p q := by
  intro x
  exact balanced_join_face v (hprod x) (hw x)
    (fun l => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1))
    (fun l => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1))
    (hT x) (hU x) (ht.balance x) (hu.balance x)

theorem certified_add_perfect [PerfectField (Residue v)] (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hw : ∀ x l, 0 < w x l)
    (hT : HeightBound v T p w) (hU : HeightBound v U q w)
    (hprod : ∀ x, Flag.UniformProduct (AlgebraicClosure (Residue v)) (Ends owner x)) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (height_test v ht hu hw hT hU (fun x => Flag.perfect_descent (hprod x)))

#print axioms gibbs_positive
#print axioms oblique_test
#print axioms height_test
#print axioms certified_add_oblique
#print axioms certified_add_perfect
end
end SmithGauge
