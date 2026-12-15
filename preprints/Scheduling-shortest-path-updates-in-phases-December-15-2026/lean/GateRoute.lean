import Mathlib.Tactic.Linarith

namespace GateRoute

/-- Collapse all excursions between visits to junctions. Costs are
measured in units of the local scale and exclude the launch price. -/
inductive Route : ℕ → ℕ → ℕ → Prop
  | start : Route 0 0 0
  | short {i h c} : Route i h c → Route (i+1) (h+3) (c+12)
  | long {i h c} : Route i h c → Route (i+1) (h+5) (c+10)
  | returnTo {i k h c a b} : Route i h c → k ≤ i → Route k (h+a) (c+b)

theorem weight {i h c : ℕ} (p : Route i h c) :
    15*i ≤ h+c ∧ 10*i ≤ c := by
  induction p with
  | start => omega
  | short _ _ => omega
  | long _ _ => omega
  | returnTo _ _ _ => omega

theorem reach (i j : ℕ) (l : j ≤ i) : Route i (3*i+2*j) (12*i-2*j) := by
  induction i generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact .start
  | succ i ih =>
    cases j with
    | zero =>
      have p := Route.short (ih 0 (by omega))
      convert p using 1
    | succ j =>
      have p := Route.long (ih j (by omega))
      convert p using 1 <;> omega

theorem improves {i j h c : ℕ} (l : j ≤ i)
    (p : Route i h c) (early : h < 3*i+2*j) : 12*i-2*j < c := by
  have := weight p
  omega

/-- Unsplit execution at a junction records any attained strict
hop-budget improvement. This is the synchronous relaxation hypothesis. -/
def Synchronous (record : ℕ → ℕ → Prop) (N : ℕ) :=
  ∀ i h c, i ≤ N → h ≤ 5*N → Route i h c →
    (∀ a b, Route i a b → a < h → c < b) → record i h

theorem required {record : ℕ → ℕ → Prop} {N : ℕ} (s : Synchronous record N)
    (i j : ℕ) (l : j ≤ i) (m : i ≤ N) : record i (3*i+2*j) :=
  s _ _ _ m (by omega) (reach i j l) (fun _ _ p h => improves l p h)

/-- A rectangular subset of the triangular array of records. -/
theorem square {record : ℕ → ℕ → Prop} {N R : ℕ} (s : Synchronous record N)
    (size : 2*R ≤ N) :
    ∃ f : Fin R × Fin R → ℕ × ℕ, Function.Injective f ∧
      ∀ p, record (f p).1 (f p).2 := by
  refine ⟨fun p => (R+p.1.val,3*(R+p.1.val)+2*p.2.val),?_,?_⟩
  · intro p q eq
    have a : R+p.1.val = R+q.1.val := congrArg Prod.fst eq
    have b : 3*(R+p.1.val)+2*p.2.val = 3*(R+q.1.val)+2*q.2.val :=
      congrArg Prod.snd eq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p
    exact required s (R+p.1.val) p.2.val (by omega) (by omega)

#print axioms weight
#print axioms reach
#print axioms improves
#print axioms required
#print axioms square
end GateRoute
