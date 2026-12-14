import SmithBridgeTwo
import SmithLiftOne
import SmithTreePrice

/-! All bivalent residue tests are unconditional, even over imperfect
fields. A network certificate needs a separate input only at branching
vertices. -/
namespace SmithMixed.Flag.Bridge
open Price
noncomputable section

variable {K L E F I J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E] [Fintype F]
    [Fintype I] [Fintype J] {A B : L → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {p : ∀ i, Law (A i)} {q : ∀ i, Law (B i)}
    {t : Chart E A} {s : Chart F B} {c : I → E → K} {d : J → F → K}

theorem mixed_small (h : Fintype.card L ≤ 2)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (ht : Joint.Balanced t c p) (hs : Joint.Balanced s d q) :
    Joint.Balanced (t.prod s) (Joint.times c d) (paired p q) := by
  rcases h.eq_or_lt with he | hl
  · obtain ⟨_,_,hh⟩ := two_of_card he
    exact hh.balanced ht hs
  have : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact (Joint.Highest.rationalRows_subsingleton K L).detection.product hp hq ht hs

end
end SmithMixed.Flag.Bridge

namespace SmithGauge
open Matrix Finset Price SmithMixed.Flag
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem balanced_join_small {L P Q : Type} [Fintype L] [DecidableEq L] [Fintype P] [Fintype Q]
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    (h : Fintype.card L ≤ 2)
    (hp : ∀ l i, 0 < (p l).w i) (hq : ∀ l i, 0 < (q l).w i)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) :=
  site_product v (Bridge.mixed_small h hp hq (site_balanced v ht) (site_balanced v hu))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Law (Fin (r e))} {q : ∀ e, Law (Fin (s e))}

def LowDegree (owner : Half E → V) := ∀ x, Fintype.card (Ends owner x) ≤ 2

def Branches (k : Type) [Field k] (owner : Half E → V) :=
  ∀ x, 3 ≤ Fintype.card (Ends owner x) → Joint.RationalDetection k (Ends owner x)

omit [Fintype V] in
theorem LowDegree.branches (k : Type) [Field k] (h : LowDegree owner) : Branches k owner :=
  fun x hx => ((show ¬ 3 ≤ 2 by decide) (hx.trans (h x))).elim

omit [Fintype V] in
theorem branch_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : Branches (Residue v) owner) :
    ProductTest v T U p q := by
  intro x
  have hp := fun l : Ends owner x => gibbs_positive v (ht.perfect l.val.1) (ht.law l.val.1)
  have hq := fun l : Ends owner x => gibbs_positive v (hu.perfect l.val.1) (hu.law l.val.1)
  rcases le_or_gt (Fintype.card (Ends owner x)) 2 with he | he
  · exact balanced_join_small v he hp hq (ht.balance x) (hu.balance x)
  exact site_product v ((hb x he).product hp hq (site_balanced v (ht.balance x))
    (site_balanced v (hu.balance x)))

theorem certified_add_small (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hl : LowDegree owner) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) :=
  certified_add v ht hu (branch_test v ht hu (hl.branches _))

#print axioms Bridge.mixed_small
#print axioms balanced_join_small
#print axioms certified_add_small
end
end SmithGauge
