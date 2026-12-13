import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
The characteristic-free ballot argument from Section 3 of the filtered product
preprint. Fix all rows other than two adjacent rows. A word is encoded by the
set of its low positions. The premises are the linear coefficient equations
from upper-unitriangular invariance, with the leading word supplied.
-/
namespace Ballot
open Finset
variable {I K : Type} [LinearOrder I] [AddCommGroup K]
variable {S : Finset (Finset I)} {c : Finset I → K} {b : ℕ}

/-- The sum vanishes after requiring a small set of low positions. -/
def Equations (S : Finset (Finset I)) (c : Finset I → K) (b : ℕ) : Prop :=
  ∀ J : Finset I, J.card < b → (∑ M ∈ S, if J ⊆ M then c M else 0) = 0

/-- Inclusion-exclusion over forbidden positions needs no division. -/
theorem avoiding (he : Equations S c b) (J H : Finset I) (h : J.card + H.card < b) :
    (∑ M ∈ S, if J ⊆ M ∧ Disjoint M H then c M else 0) = 0 := by
  induction H using Finset.induction_on generalizing J with
  | empty => simpa using he J (by simpa using h)
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi] at h
    have hu := ih J (by omega)
    have hv := ih (insert i J) (by have := card_insert_le i J; omega)
    have hw := congrArg₂ HSub.hSub hu hv
    rw [sub_zero, ← sum_sub_distrib] at hw
    refine Eq.trans ?_ hw
    apply sum_congr rfl
    intro M _
    by_cases hm : i ∈ M <;> simp [disjoint_insert_right, insert_subset_iff, hm]

/-- Every deletion of a low position from B in another nonzero word M
has an earlier low position in M absent from B. Equivalently, B is
lexicographically leading when the high row is preferred. -/
def Leading (S : Finset (Finset I)) (c : Finset I → K) (B : Finset I) : Prop :=
  B ∈ S ∧ c B ≠ 0 ∧ ∀ M ∈ S, c M ≠ 0 →
    ∀ i ∈ B, i ∉ M → ∃ j ∈ M, j ∉ B ∧ j < i

/-- For every prefix, the leading nonzero word has at least as many high
as low letters. The coefficients may be in any additive abelian group. -/
theorem leading_ballot (he : Equations S c b) (hc : ∀ M ∈ S, c M ≠ 0 → M.card = b)
    {B : Finset I} (hb : Leading S c B) (P : Finset I)
    (hp : ∀ (i j : I), i ∈ P → j < i → j ∈ P) :
    (B ∩ P).card ≤ (P \ B).card := by
  by_contra! h
  obtain ⟨hb,hne,hlead⟩ := hb
  have hcB := hc B hb hne
  have hsmall : (B \ P).card + (P \ B).card < b := by
    have := card_sdiff_add_card_inter B P
    omega
  have hz := avoiding he (B \ P) (P \ B) hsmall
  rw [sum_eq_single B] at hz
  · rw [ite_eq_left ⟨sdiff_subset, disjoint_sdiff⟩] at hz
    exact hne hz
  · intro M hm hmb
    split
    · rename_i hgood
      by_contra hcm
      apply hmb
      symm
      apply eq_of_subset_of_card_le _ (by rw [hc M hm hcm, hcB])
      intro i hi
      by_contra him
      have hip : i ∈ P := by
        by_contra hin
        exact him (hgood.1 (mem_sdiff.mpr ⟨hi, hin⟩))
      obtain ⟨j,hjm,hjb,hji⟩ := hlead M hm hcm i hi him
      exact disjoint_left.mp hgood.2 hjm (mem_sdiff.mpr ⟨hp i j hip hji,hjb⟩)
    · rfl
  · exact fun h => (h hb).elim

section Shear

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I]

/-- Supply just two input vectors, the other letters having been fixed. -/
def word (lo hi : V) (M : Finset I) : I → V := fun i => if i ∈ M then lo else hi

/-- A single unit shear suffices for the equations, even over a finite field.
Multilinearity supplies the sum over low sets containing J. -/
theorem equations_of_shear (f : MultilinearMap R (fun _ : I => V) R) (lo hi : V)
    (content : ∀ M : Finset I, f (word lo hi M) ≠ 0 → M.card = b)
    (shear : ∀ J : Finset I, f (word lo (lo + hi) J) = f (word lo hi J)) :
    Equations univ (fun M => f (word lo hi M)) b := by
  intro J hJ
  let a : I → V := fun _ => lo
  let d : I → V := fun i => if i ∈ J then 0 else hi
  have hadd : word lo (lo + hi) J = a + d := by
    funext i
    by_cases h : i ∈ J <;> simp [word, a, d, h]
  calc
    _ = ∑ M : Finset I, f (M.piecewise a d) := by
      refine sum_congr rfl fun M _ => ?_
      split
      · rename_i h
        apply congrArg f
        funext i
        by_cases him : i ∈ M
        · simp [word, a, him]
        · have hij : i ∉ J := fun hj => him (h hj)
          simp [word, d, him, hij]
      · rename_i h
        obtain ⟨i,hij,him⟩ := Finset.not_subset.mp h
        symm
        exact f.map_coord_zero i (by simp [d, him, hij])
    _ = f (a + d) := (f.map_add_univ a d).symm
    _ = f (word lo hi J) := by rw [← hadd, shear]
    _ = 0 := by
      apply Classical.byContradiction
      intro hn
      exact hJ.ne (content J hn)

/-- The leading-word ballot condition directly for multilinear forms,
assuming fixed content and invariance under the unit shear on these inputs. -/
theorem multilinear_ballot (f : MultilinearMap R (fun _ : I => V) R) (lo hi : V)
    (content : ∀ M : Finset I, f (word lo hi M) ≠ 0 → M.card = b)
    (shear : ∀ J : Finset I, f (word lo (lo + hi) J) = f (word lo hi J))
    {B : Finset I} (hb : Leading univ (fun M => f (word lo hi M)) B)
    (P : Finset I) (hp : ∀ (i j : I), i ∈ P → j < i → j ∈ P) :
    (B ∩ P).card ≤ (P \ B).card :=
  leading_ballot (equations_of_shear f lo hi content shear) (fun M _ => content M) hb P hp

end Shear

#print axioms multilinear_ballot

#print axioms leading_ballot
end Ballot
