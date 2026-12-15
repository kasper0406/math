import Trace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace OrderedBuckets.Waves
open Finset
open scoped Classical
noncomputable section

/-- A letter 0..k-1 is active from round letter+1 on. -/
def startGap (k t : ℕ) := if t = k then 0 else 2*(k+1-t)
def threshold (k j : ℕ) := 2*(k-j)+1

theorem signal {k t j : ℕ} (hj : j < k) (ht : t ≤ k) :
    startGap k t < threshold k j ↔ j < t := by
  unfold startGap threshold
  split <;> omega

variable {s k : ℕ}
abbrev Word (s k : ℕ) := Fin s → Fin k
def Records (first : Fin s → ℕ) (w : Word s k) :=
  ∀ x t, t ≤ k → (first x ≤ t ↔ startGap k t < threshold k (w x).val)

theorem read {first : Fin s → ℕ} {w : Word s k} (rec : Records first w) (x : Fin s) :
    first x = (w x).val+1 := by
  have a := (rec x _ (w x).isLt.le).trans (signal (w x).isLt (w x).isLt.le)
  have b := (rec x _ (w x).isLt).trans (signal (w x).isLt (w x).isLt)
  omega

theorem one {first : Fin s → ℕ} {A : Finset (Word s k)}
    (ok : ∀ w ∈ A, Records first w) : A.card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  funext x
  exact Fin.ext (Nat.succ.inj ((read (ok _ hp) x).symm.trans (read (ok _ hq) x)))

inductive Tree (s k : ℕ) : ℕ → ℕ → Prop
  | leaf (first : Fin s → ℕ) (A : Finset (Word s k)) (ok : ∀ w ∈ A, Records first w) :
      Tree s k A.card 0
  | node {x y z a b c} : Tree s k x a → Tree s k y b → Tree s k z c →
      Tree s k (x+y+z) (a+b+c+(x+y+z))

theorem lower {c : ℕ} (tree : Tree s k (k^s) c) :
    (k:ℝ)^s * (s * Real.log k) ≤ (c:ℝ)*Real.log 3 := by
  have conv {n d : ℕ} (p : Tree s k n d) : Runs 0 n d 0 := by
    induction p with
    | leaf first A ok =>
      simpa using (Runs.leaf (r:=0) A.card 0 (by simpa using one ok))
    | node _ _ _ a b e => exact .branch a b e
  simpa [Real.log_pow] using accounting (conv tree)

#print axioms signal
#print axioms read
#print axioms one
#print axioms lower
end
end OrderedBuckets.Waves
