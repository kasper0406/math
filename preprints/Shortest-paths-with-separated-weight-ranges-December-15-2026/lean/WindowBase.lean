import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Window semantics. All costs in a statement use the same units.
The vertex type can be restricted to the reachable part. -/
namespace WindowSSSP
noncomputable section
variable {V : Type}
abbrev Arcs (V : Type) := V → V → ℝ → Prop
abbrev Offers (V : Type) := V → ℝ → Prop
variable (d : V → ℝ) (E : Arcs V) (S : V → Prop) (A B : ℝ) (Q : Offers V)

def Live (v : V) := S v ∧ A ≤ d v ∧ d v < B

/-- A tight walk in one component and time window. -/
inductive Tight : V → Prop
  | start {v} : Live d S A B v → Q v (d v) → Tight v
  | step {u v w} : Tight u → E u v w → 0 ≤ w → d u + w = d v →
      Live d S A B v → Tight v

structure Cover : Prop where
  safe : ∀ v c, Q v c → Live d S A B v ∧ d v ≤ c ∧ c < B
  all : ∀ v, Live d S A B v → Tight d E S A B Q v

def Exact (D : Offers V) := ∀ v c, D v c ↔ Live d S A B v ∧ c = d v

def Minima (R : Offers V) :=
  (∀ v c, R v c → Q v c ∧ ∀ x, Q v x → c ≤ x) ∧
  ∀ v x, Q v x → ∃ c, R v c

variable {d E S A B Q} {u v : V} {c T : ℝ} {D R : Offers V}

theorem Tight.live (h : Tight d E S A B Q v) : Live d S A B v := by
  cases h with
  | start l _ => exact l
  | step _ _ _ _ l => exact l

theorem Tight.root (h : Tight d E S A B Q v) :
    ∃ x, Q x (d x) ∧ d x ≤ d v := by
  induction h with
  | start l q => exact ⟨_,q,le_rfl⟩
  | step _ _ pos eq _ ih =>
    obtain ⟨x,q,hx⟩ := ih
    exact ⟨x,q,by linarith⟩

theorem lower_from_seed (h : Cover d E S A B Q) (m : ∀ x z, Q x z → T ≤ z)
    (l : Live d S A B v) : T ≤ d v := by
  obtain ⟨x,q,hx⟩ := (h.all v l).root
  exact (m _ _ q).trans hx

/-- A shorter or shifted horizon is allowed when it contains exactly the same
true distances. The algorithm can reduce offers as it sweeps the walk. -/
theorem adjust {X Y : ℝ} (h : Cover d E S A B Q)
    (same : ∀ x, Live d S A B x ↔ Live d S X Y x)
    (safe : ∀ x z, R x z → Live d S A B x ∧ d x ≤ z ∧ z < Y)
    (pass : ∀ x z, Q x z → z < Y → ∃ y, R x y ∧ y ≤ z) :
    Cover d E S X Y R := by
  refine ⟨fun x z r => ⟨(same x).mp (safe x z r).1,(safe x z r).2⟩,?_⟩
  intro x l
  have t := h.all x ((same x).mpr l)
  clear l
  induction t with
  | @start v a q =>
    have b := (same v).mp a
    obtain ⟨y,r,e⟩ := pass _ _ q b.2.2
    exact .start b ((le_antisymm e (safe _ _ r).2.1) ▸ r)
  | step _ e p eq a ih => exact .step ih e p eq ((same _).mp a)

theorem narrow {F : Arcs V} (h : Cover d E S A B Q)
    (keep : ∀ x y w, E x y w → w < B-A → F x y w) :
    Cover d F S A B Q := by
  refine ⟨h.safe,?_⟩
  intro x l
  have t := h.all x l
  clear l
  induction t with
  | start a q => exact .start a q
  | step prev e p eq a ih =>
    exact .step ih (keep _ _ _ e (by linarith [prev.live.2.1,a.2.2])) p eq a

theorem component {C : V → Prop} (h : Cover d E S A B Q)
    (closed : ∀ x y w, E x y w → Live d S A B x → Live d S A B y → C y → C x) :
    Cover d E (fun x => S x ∧ C x) A B (fun x z => Q x z ∧ C x) := by
  constructor
  · rintro x z ⟨q,a⟩
    obtain ⟨⟨b,c,f⟩,g⟩ := h.safe x z q
    exact ⟨⟨⟨b,a⟩,c,f⟩,g⟩
  · rintro x ⟨⟨b,a⟩,g⟩
    have t := h.all x ⟨b,g⟩
    clear b g
    induction t with
    | start l q => exact .start ⟨⟨l.1,a⟩,l.2⟩ ⟨q,a⟩
    | step prev e p eq l ih => exact .step (ih (closed _ _ _ e prev.live l a)) e p eq ⟨⟨l.1,a⟩,l.2⟩

theorem base (h : Cover d (fun _ _ _ => False) S A B Q)
    (m : Minima Q D) : Exact d S A B D := by
  have ready (x) (l : Live d S A B x) : Q x (d x) := by
    cases h.all x l with
    | start _ q => exact q
    | step _ e => contradiction
  have sound (x z) (r : D x z) : Live d S A B x ∧ z = d x := by
    obtain ⟨q,least⟩ := m.1 _ _ r
    obtain ⟨l,b,_⟩ := h.safe _ _ q
    exact ⟨l,le_antisymm (least _ (ready x l)) b⟩
  intro x z
  refine ⟨sound _ _,?_⟩
  rintro ⟨l,rfl⟩
  obtain ⟨y,r⟩ := m.2 _ _ (ready x l)
  exact (sound _ _ r).2 ▸ r

theorem carry {a x y w : ℝ} (triangle : d v ≤ d u + w) (step : w ≤ 2*a)
    (left : d u ≤ x) (right : d v ≤ y) :
    d v ≤ min y (x+2*a) ∧ min y (x+2*a) ≤ y ∧
    (y = d v → min y (x+2*a) = d v) := by
  have b : d v ≤ min y (x+2*a) := le_min right (by linarith)
  exact ⟨b,min_le_left _ _,fun h => le_antisymm ((min_le_left _ _).trans h.le) b⟩

#print axioms Tight.root
#print axioms lower_from_seed
#print axioms adjust
#print axioms narrow
#print axioms component
#print axioms base
#print axioms carry
end
end WindowSSSP
