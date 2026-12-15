import Trace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

namespace OrderedBuckets.Forest
open Finset
open scoped Classical
noncomputable section

/-- Sorted strictly increasing sequences are determined by their ranges. -/
theorem one_side {s r : ℕ} {a b : Fin s → Fin r}
    (am : StrictMono a) (bm : StrictMono b)
    (same : ∀ i, ∃ j, a j = b i) (i : Fin s) : a i ≤ b i := by
  suffices ∀ n : ℕ, ∀ k : Fin s, k.val = n → a k ≤ b k from this i i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hn
    obtain ⟨j,e⟩ := same k
    rcases lt_or_ge j k with p|p
    · have h := ih j.val (by omega) j rfl
      exact False.elim ((bm p).not_ge (e ▸ h))
    · exact (am.monotone p).trans_eq e

variable {s h : ℕ}
abbrev Input (s h : ℕ) := Fin (s+s) → Fin (2^h)

structure Decode (s : ℕ) where
  read : Fin s → Fin (s+s)
  rest : Fin s → Fin (s+s)
  all : ∀ x, (∃ i, read i = x) ∨ ∃ i, rest i = x

def packed (d : Decode s) (a : Input s h) (i : Fin s) : Fin (2^h+s) :=
  ⟨(a (d.read i)).val + i.val,by omega⟩

theorem packed_mono {d : Decode s} {a : Input s h} (ok : Monotone (a ∘ d.read)) :
    StrictMono (packed d a) := by
  intro i j l
  have p := ok l.le
  change (a (d.read i)).val ≤ (a (d.read j)).val at p
  change (a (d.read i)).val + i.val < (a (d.read j)).val + j.val
  omega

theorem limit {d : Decode s} {A : Finset (Input s h)}
    (ok : ∀ a ∈ A, Monotone (a ∘ d.read)) :
    A.card ≤ 2 ^ (2^h+s+h*s) := by
  let code (a : A) : Finset (Fin (2^h+s)) × (Fin s → Fin (2^h)) :=
    (univ.image (packed d a.val),a.val ∘ d.rest)
  have side (a b : A) (e : code a = code b) (i : Fin s) :
      packed d a.val i ≤ packed d b.val i := by
    refine one_side (packed_mono (ok _ a.property)) (packed_mono (ok _ b.property)) ?_ i
    intro k
    have q : univ.image (packed d a.val) = univ.image (packed d b.val) :=
      congrArg Prod.fst e
    have p : packed d b.val k ∈ univ.image (packed d a.val) := by
      rw [q]
      exact mem_image_of_mem _ (mem_univ k)
    obtain ⟨j,_,r⟩ := mem_image.mp p
    exact ⟨j,r⟩
  have inj : Function.Injective code := by
    intro a b e
    apply Subtype.ext
    funext x
    rcases d.all x with ⟨i,rfl⟩|⟨i,rfl⟩
    · have q := congrArg Fin.val (le_antisymm (side a b e i) (side b a e.symm i))
      exact Fin.ext (Nat.add_right_cancel q)
    · exact congrFun (congrArg Prod.snd e) i
  have c := Fintype.card_le_of_injective code inj
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,pow_add,pow_mul] using c

/-- The selected half and its observed order may vary with the leaf. -/
inductive Tree (s h : ℕ) : ℕ → ℕ → Prop
  | leaf (d : Decode s) (A : Finset (Input s h))
      (ok : ∀ a ∈ A, Monotone (a ∘ d.read)) : Tree s h A.card 0
  | branch {x y z j k l} : Tree s h x j → Tree s h y k → Tree s h z l →
      Tree s h (x+y+z) (j+k+l+(x+y+z))

theorem lower_bound {N c : ℕ} (tree : Tree s h N c) :
    (N:ℝ)*Real.log N ≤ (c:ℝ)*Real.log 3 + (N:ℝ)*(2^h+s+h*s : ℕ)*Real.log 2 := by
  have conv {n t : ℕ} (p : Tree s h n t) : Runs (2^h+s+h*s) n t 0 := by
    induction p with
    | leaf d A ok =>
      simpa using (Runs.leaf (r:=2^h+s+h*s) A.card 0 (by simpa using limit ok))
    | branch _ _ _ a b g => exact .branch a b g
  simpa using accounting (conv tree)

#print axioms one_side
#print axioms packed_mono
#print axioms limit
#print axioms lower_bound
end
end OrderedBuckets.Forest
