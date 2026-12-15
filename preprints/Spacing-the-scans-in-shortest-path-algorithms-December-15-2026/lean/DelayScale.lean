import DelayRail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace DelayRail
open Finset
open scoped Classical

/-- Distinct scans in one dyadic annulus from one receiving row. -/
theorem annulus (r : Rail) (i q B D : ℕ) (size : D*B ≤ q)
    (pos : 0 < B) (ok : i+2*q ≤ r.limit)
    (good : ∀ u, i ≤ u → u < i+2*q → r.gap u ≤ B) :
    ∃ times : Fin D → ℕ, Function.Injective times ∧
      ∀ x, r.out i (times x) ∧ r.entry (i+q) ≤ times x ∧ times x < r.entry (i+2*q) := by
  let j (x : Fin D) := i+q+x.val*B
  have room (x : Fin D) : j x + B ≤ i+2*q := by
    have := Nat.mul_le_mul_right B x.isLt
    rw [Nat.succ_mul] at this
    unfold j
    omega
  have existsAt (x : Fin D) : ∃ t, r.out i t ∧ r.entry (j x) ≤ t ∧ t < r.entry (j x+B) :=
    assigned r (by unfold j; omega) (by have := room x; omega) pos
      (fun u l h => good _ l (by have := room x; omega))
  choose times ht using existsAt
  have ordered : StrictMono times := by
    intro x y le
    have ord : x.val+1 ≤ y.val := le
    have p := Nat.mul_le_mul_right B ord
    rw [Nat.add_mul,one_mul] at p
    have h : j x+B ≤ j y := by unfold j; omega
    exact separation r (ht x).2.2 h (ht y).2.1
  refine ⟨times,ordered.injective,?_⟩
  intro x
  exact ⟨(ht x).1,(r.strict.monotone (show i+q ≤ j x by unfold j; omega)).trans
    (ht x).2.1,(ht x).2.2.trans_le (r.strict.monotone (room x))⟩

/-- Block sizes billed to a single vertex double and are all
strictly below four times D times its period. -/
inductive Bills (cap : ℕ) : ℕ → ℕ → Prop
  | none : Bills cap 0 0
  | push {last sum s} : Bills cap last sum → 2*last ≤ s → s < cap →
      Bills cap s (sum+s)

theorem geometric {cap last total : ℕ} (a : Bills cap last total) :
    total ≤ 2*last ∧ last ≤ cap := by
  induction a with
  | none => omega
  | push _ _ _ ih => omega

theorem overpaid {n D : ℕ} (gap last bill : Fin n → ℕ)
    (h : ∀ x, Bills (4*D*gap x) (last x) (bill x)) :
    ∑ x, bill x ≤ 8*D*∑ x, gap x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have := geometric (h x)
  rw [show 8*D*gap x = 2*(4*D*gap x) by rw [← Nat.mul_assoc,← Nat.mul_assoc]]
  omega

/-- An abstract dyadic accounting certificate. Each scale partitions
the same n vertices. Twice the scan count pays D per unit of good mass. -/
theorem lower {n D C L good scans : ℕ} (gap last bill : Fin n → ℕ)
    (h : ∀ x, Bills (4*D*gap x) (last x) (bill x))
    (capacity : ∑ x, gap x ≤ C*n) (chooseD : 16*D*C ≤ L)
    (all : good + ∑ x, bill x = L*n)
    (paid : D*good ≤ 2*scans) : D*(L*n) ≤ 4*scans := by
  have h1 := (overpaid gap last bill h).trans (Nat.mul_le_mul_left _ capacity)
  have h2 := Nat.mul_le_mul_right n chooseD
  rw [show 16*D*C*n = 2*(8*D*(C*n)) by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    ] at h2
  have part : L*n ≤ 2*good := by omega
  have mul := Nat.mul_le_mul_left D part
  rw [show D*(2*good) = 2*(D*good) by ac_rfl] at mul
  omega

/-- Levels containing changed releases may be discarded, block by block.
A dyadic cutoff bounds the total mass of these exclusions. -/
theorem edited {n D C L good scans edited s p : ℕ} (gap last bill : Fin n → ℕ)
    (h : ∀ x, Bills (4*D*gap x) (last x) (bill x))
    (capacity : ∑ x, gap x ≤ C*n) (chooseD : 32*D*C ≤ L)
    (cut : 8*p*s ≤ n) (affected : edited ≤ 2*p*s) (pos : 0 < L)
    (all : good + ∑ x, bill x + edited = L*n)
    (paid : D*good ≤ 2*scans) : D*(L*n) ≤ 4*scans := by
  have h1 := (overpaid gap last bill h).trans (Nat.mul_le_mul_left _ capacity)
  have h2 := Nat.mul_le_mul_right n chooseD
  have h3 : n ≤ L*n := by simpa using Nat.mul_le_mul_right n pos
  rw [show 32*D*C*n = 4*(8*D*(C*n)) by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]] at h2
  rw [show 8*p*s = 4*(2*p*s) by rw [← Nat.mul_assoc,← Nat.mul_assoc]] at cut
  have part : L*n ≤ 2*good := by omega
  have mul := Nat.mul_le_mul_left D part
  rw [show D*(2*good) = 2*(D*good) by ac_rfl] at mul
  omega

/-- With a constant spacing bound B, every row in the first half
has distinct transmissions for D windows, even with earlier scans. -/
theorem rectangle (r : Rail) (q D B : ℕ) (pos : 0 < B) (size : D*B ≤ q)
    (room : 4*q ≤ r.limit) (good : ∀ i, i < r.limit → r.gap i ≤ B) :
    ∃ f : Fin (2*q) × Fin D → ℕ × ℕ, Function.Injective f ∧
      ∀ p, (f p).1 = p.1.val ∧ r.out (f p).1 (f p).2 := by
  have sets (i : Fin (2*q)) :=
    annulus r i.val q B D size pos (by omega) (fun u _ _ => good _ (by omega))
  choose times ht using sets
  refine ⟨fun p => (p.1.val, times p.1 p.2), ?_, fun p => ⟨rfl,((ht p.1).2 p.2).1⟩⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have a : i = j := Fin.ext (show i.val = j.val from congrArg Prod.fst eq)
  subst j
  have b : times i x = times i y := congrArg Prod.snd eq
  rw [(ht i).1 b]

theorem barrier {start remaining b deadline release : ℕ}
    (prev : deadline ≤ start+remaining)
    (date : release = start+(remaining+b)) :
    max release (deadline+b) = release := by omega

#print axioms rectangle
#print axioms edited
#print axioms barrier
#print axioms annulus
#print axioms geometric
#print axioms overpaid
#print axioms lower
end DelayRail
