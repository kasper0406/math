import Transfer

namespace OrderedBuckets.Split.Region
open Finset
noncomputable section

/-- Two consecutive unit and triple-unit arcs cannot both be local on
an arm where every local subpath has length ratio at most two. -/
theorem crossing (x y : Prop) (localRule : x → y → (3:ℕ) ≤ 1+1) : ¬ x ∨ ¬ y := by
  by_cases a : x
  · exact Or.inr fun b => by have := localRule a b; omega
  · exact Or.inl a

/-- A common additive offset cancels. b bounds the length of a whole
short chain and step is the gap between consecutive types. -/
def Window (a b step : ℝ) (i : ℕ) (t : ℝ) :=
  a + i*step ≤ t ∧ t ≤ a + i*step + b

variable {a b step : ℝ} {i j : ℕ} {u v : ℝ}
theorem earlier (gap : b < step) (pos : 0 ≤ b) (ij : i < j)
    (x : Window a b step i u) (y : Window a b step j v) : u < v := by
  have p : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
  linarith [x.2,y.1,mul_le_mul_of_nonneg_right p (pos.trans gap.le)]

variable {r h : ℕ}
structure Visits (r h : ℕ) where
  group : Fin r → ℕ
  left : Fin (2^h) → ℕ
  right : Fin (2^h) → ℕ

structure Timing (s : Visits r h) (p : Instance r h) (a b step : ℝ) (time : ℕ → ℝ) : Prop where
  order : Monotone time
  gap : b < step
  pos : 0 ≤ b
  group : ∀ x, Window a b step (3*(p x).val) (time (s.group x))
  left : ∀ l, Window a b step (3*l.val+1) (time (s.left l))
  right : ∀ l, Window a b step (3*l.val+2) (time (s.right l))

variable {s : Visits r h} {p : Instance r h} {time : ℕ → ℝ}

theorem split (z : Timing s p a b step time) (l : Fin (2^h)) : s.left l < s.right l :=
  lt_of_not_ge (fun bad =>
    (earlier z.gap z.pos (by omega) (z.left l) (z.right l)).not_ge (z.order bad))

theorem track (z : Timing s p a b step time)
    (pair : ∀ i : Fin (2^h), i.val+1 < 2^h → s.left i < s.right i) (x : Fin r) :
    Follows ⟨s.group,s.left,s.right,pair⟩ p x := by
  intro l _
  constructor
  · intro le
    exact (lt_of_not_ge (fun bad =>
      (earlier z.gap z.pos (by omega) (z.group x) (z.left l)).not_ge (z.order bad))).le
  · intro le
    exact (lt_of_not_ge (fun bad =>
      (earlier z.gap z.pos (by omega) (z.right l) (z.group x)).not_ge (z.order bad))).le

theorem decode {q : Instance r h} {other : ℕ → ℝ} (z : Timing s p a b step time)
    (k : Timing s q a b step other) : p = q := by
  have pair : ∀ i : Fin (2^h), i.val+1 < 2^h → s.left i < s.right i :=
    fun i _ => split z i
  exact funext fun x => agree (track z pair x) (track k pair x)

inductive Tree (r h : ℕ) (a b step : ℝ) : ℕ → ℕ → Prop
  | leaf (s : Visits r h) (A : Finset (Instance r h))
      (ok : ∀ p ∈ A, ∃ t, Timing s p a b step t) : Tree r h a b step A.card 0
  | branch {i j k x y z} : Tree r h a b step i x → Tree r h a b step j y →
      Tree r h a b step k z → Tree r h a b step (i+j+k) (x+y+z+(i+j+k))

theorem lower {c : ℕ} (tree : Tree r h a b step ((2^h)^r) c) :
    ((2:ℝ)^h)^r * (r * (h * Real.log 2)) ≤ (c:ℝ)*Real.log 3 := by
  have conv {n d : ℕ} (p : Tree r h a b step n d) : Runs 0 n d 0 := by
    induction p with
    | leaf s A ok =>
      have one : A.card ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        obtain ⟨_,u⟩ := ok x hx
        obtain ⟨_,v⟩ := ok y hy
        exact decode u v
      simpa using (Runs.leaf (r:=0) A.card 0 (by simpa using one))
    | branch _ _ _ l m n => exact .branch l m n
  simpa [Real.log_pow] using accounting (conv tree)

#print axioms crossing
#print axioms earlier
#print axioms split
#print axioms track
#print axioms decode
#print axioms lower
end
end OrderedBuckets.Split.Region
