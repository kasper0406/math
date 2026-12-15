import GateRoute
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace GateRoute

/-- Elementary timing abstraction before the first split in a copy. -/
structure Clock where
  phase : ℕ → ℕ
  tick : ℕ → ℕ
  warm : phase 0 + tick 0 ≤ 1
  next : ∀ i, (phase (i+1) = phase i ∧ tick (i+1) = tick i+1) ∨
    (phase (i+1) = phase i+1 ∧ tick (i+1) = 0)

theorem early (t : Clock) (i : ℕ) : t.phase i+t.tick i ≤ i+1 := by
  induction i with
  | zero => exact t.warm
  | succ i ih => rcases t.next i with h|h <;> omega

/-- Across copies, a fast offer in a later block forces every earlier
block's offers to be fast. At most one block can be mixed. -/
theorem one_split {q : ℕ} (fast slow : Fin q → Prop)
    (ord : ∀ i j, i < j → fast j → ¬slow i)
    {a b : Fin q} (x : fast a ∧ slow a) (y : fast b ∧ slow b) : a = b := by
  rcases lt_trichotomy a b with l|e|g
  · exact False.elim (ord a b l y.1 x.2)
  · exact e
  · exact False.elim (ord b a g x.1 y.2)

variable {q N : ℕ}

def Early (t : Clock) (N i : ℕ) (h : i ≤ 5*N) :
    Fin (5*N+2) × Fin (5*N+2) :=
  (⟨t.phase i,by have := early t i; omega⟩,
   ⟨t.tick i,by have := early t i; omega⟩)

/-- Each copy has either a first split by hop 5N or its whole
synchronous trace. Visit times may depend on all earlier results. -/
structure Traces (q N : ℕ) where
  bad : Fin q → Prop
  date : Fin q → Clock
  split : (c : Fin q) → bad c → ℕ
  limit : ∀ c h, split c h ≤ 5*N
  unique : ∀ c d h k,
    (date c).phase (split c h) = (date d).phase (split d k) →
    (date c).tick (split c h) = (date d).tick (split d k) → c = d
  log : Fin q → ℕ → ℕ → Prop
  clean : ∀ c, ¬bad c → Synchronous (log c) N

open scoped Classical

theorem bad_count (t : Traces q N) :
    Fintype.card {c // t.bad c} ≤ (5*N+2)*(5*N+2) := by
  let f (c : {c // t.bad c}) :=
    Early (t.date c.val) N (t.split c.val c.property) (t.limit _ _)
  have p : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply t.unique x.val y.val x.property y.property
    · exact congrArg (fun z => z.1.val) he
    · exact congrArg (fun z => z.2.val) he
  simpa using Fintype.card_le_of_injective f p

theorem clean_count (t : Traces q N) (size : 2*((5*N+2)*(5*N+2)) ≤ q) :
    q ≤ 2*Fintype.card {c // ¬t.bad c} := by
  have p := bad_count t
  have h := Fintype.card_subtype_compl t.bad
  rw [Fintype.card_fin] at h
  omega

/-- Inject all clean squares into the recorded slots of the execution. -/
theorem adaptive {R slots : ℕ} (t : Traces q N) (size : 2*((5*N+2)*(5*N+2)) ≤ q)
    (fit : 2*R ≤ N)
    (pos : Fin q → ℕ → ℕ → Fin slots)
    (distinct : ∀ c i j d k l, t.log c i j → t.log d k l →
      pos c i j = pos d k l → c = d ∧ i = k ∧ j = l) :
    q*(R*R) ≤ 2*slots := by
  let Good := {c // ¬ t.bad c}
  have regions (c : Good) := square (t.clean c.val c.property) fit
  choose f hf using regions
  let g (p : Good × (Fin R × Fin R)) :=
    pos p.1.val (f p.1 p.2).1 (f p.1 p.2).2
  have inj : Function.Injective g := by
    rintro ⟨c,x⟩ ⟨d,y⟩ e
    obtain ⟨a,b,h⟩ := distinct _ _ _ _ _ _ ((hf c).2 x) ((hf d).2 y) e
    have same : c = d := Subtype.ext a
    subst d
    rw [(hf c).1 (Prod.ext b h)]
  have l : Fintype.card Good * (R*R) ≤ slots := by
    simpa using Fintype.card_le_of_injective g inj
  have m := Nat.mul_le_mul_right (R*R) (clean_count t size)
  rw [Nat.mul_assoc] at m
  exact m.trans (Nat.mul_le_mul_left 2 l)

#print axioms early
#print axioms one_split
#print axioms bad_count
#print axioms clean_count
#print axioms adaptive
end GateRoute
