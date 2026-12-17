import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Collective certification and the path bound for correction territories. -/
namespace CycleSSSP.Kite

variable {V : Type} {E : V → V → ℝ → Prop} {U L : V → ℝ}

inductive Blocked (E : V → V → ℝ → Prop) (U L : V → ℝ) : V → Prop where
  | mark {x y w} : E x y w → U x+w < U y → Blocked E U L y
  | next {x y w} : Blocked E U L x → E x y w → L x+w < U y → Blocked E U L y

def Certified (E : V → V → ℝ → Prop) (U L : V → ℝ) (S : V → Prop) : Prop :=
  ∀ x y w, E x y w → S y →
    (S x → U y ≤ U x+w) ∧ (¬ S x → U y ≤ L x+w)

theorem complement : Certified E U L (fun x => ¬ Blocked E U L x) := by
  intro x y w e ok
  constructor
  · intro _
    exact le_of_not_gt fun t => ok (.mark e t)
  · intro h
    exact le_of_not_gt fun t => ok (.next (not_not.mp h) e t)

theorem maximal {S : V → Prop} (cert : Certified E U L S)
    (bounds : ∀ x, L x ≤ U x) {y : V} (mem : S y) : ¬ Blocked E U L y := by
  intro b
  induction b with
  | @mark x y w e t =>
    obtain ⟨a,b⟩ := cert _ _ _ e mem
    by_cases h : S x
    · exact (not_lt_of_ge (a h)) t
    · have l := b h
      have u := bounds x
      linarith
  | next _ e t ih =>
    exact (not_lt_of_ge ((cert _ _ _ e mem).2 ih)) t

inductive Walk (E : V → V → ℝ → Prop) (start : V → ℝ) : V → ℝ → Prop where
  | seed (x : V) : Walk E start x (start x)
  | step {x y c w} : Walk E start x c → E x y w → Walk E start y (c+w)

theorem safe {S : V → Prop} {start : V → ℝ} (cert : Certified E U L S)
    (cap : ∀ x, U x ≤ start x) (lower : ∀ x c, Walk E start x c → L x ≤ c)
    {x : V} {c : ℝ} (path : Walk E start x c) (mem : S x) : U x ≤ c := by
  induction path with
  | seed v => exact cap v
  | @step u v t w p e ih =>
    obtain ⟨a,b⟩ := cert _ _ _ e mem
    by_cases h : S u
    · have hu := ih h
      have hv := a h
      linarith
    · have l := b h
      have t' := lower _ _ p
      linarith

/-- A trace records only the vertices reached by positive gain steps.
On a simple path a positive head is always new. -/
inductive Trace [DecidableEq V] (own : V → V) (bonus leak : V → ℝ) :
    V → Finset V → ℝ → Prop where
  | start (x : V) : Trace own bonus leak x ∅ 0
  | same {x y S d s} : Trace own bonus leak x S d →
      own x = own y → 0 ≤ s → bonus x ≤ bonus y+s →
      Trace own bonus leak y S (d-s)
  | exit {x y S d s} : Trace own bonus leak x S d →
      0 ≤ s → bonus x ≤ s → Trace own bonus leak y S (d-s)
  | gain {x y S d g} : Trace own bonus leak x S d →
      y ∉ S → own y = y → (own x = y ∨ bonus x = 0) →
      g ≤ leak y + bonus y → Trace own bonus leak y (insert y S) (d+g)

variable [DecidableEq V] {own : V → V} {bonus leak : V → ℝ}

theorem account (pos : ∀ x, 0 ≤ bonus x) {x : V} {d : ℝ} {S : Finset V}
    (walk : Trace own bonus leak x S d) :
    d ≤ (∑ i ∈ S, leak i) + if own x ∈ S then bonus x else 0 := by
  induction walk with
  | start x => simp
  | same _ eq nonneg paid ih =>
    rw [eq] at ih
    split_ifs at ih ⊢ <;> linarith
  | @exit x y S d s _ nonneg paid ih =>
    have hy := pos y
    split_ifs at ih ⊢ <;> linarith
  | @gain x y S d g _ fresh root stop pay ih =>
    rw [Finset.sum_insert fresh, root, ite_eq_left (Finset.mem_insert_self _ _)]
    rcases stop with same | zero
    · rw [same,ite_eq_right fresh] at ih
      linarith
    · simp only [zero,ite_self,add_zero] at ih
      linarith

theorem limit (pos : ∀ x, 0 ≤ bonus x) (lp : ∀ x, 0 ≤ leak x)
    {x : V} {d : ℝ} {S all : Finset V} (walk : Trace own bonus leak x S d)
    (inside : S ⊆ all) : d ≤ (∑ i ∈ all, leak i) + bonus x := by
  have t := account pos walk
  have h : (∑ i ∈ S, leak i) ≤ ∑ i ∈ all, leak i :=
    Finset.sum_le_sum_of_subset_of_nonneg inside (fun i _ _ => lp i)
  have b := pos x
  split_ifs at t <;> linarith

theorem avoid (pos : ∀ x, 0 ≤ bonus x) (lp : ∀ x, 0 ≤ leak x)
    {x y : V} {d : ℝ} {S all : Finset V} (walk : Trace own bonus leak x S d)
    (inside : S ⊆ all) (fresh : y ∉ S) (member : y ∈ all) :
    d ≤ (∑ i ∈ all, leak i) - leak y + if own x = y then 0 else bonus x := by
  have t := account pos walk
  have sub : insert y S ⊆ all := Finset.insert_subset member inside
  have h : (∑ i ∈ insert y S, leak i) ≤ ∑ i ∈ all, leak i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => lp i)
  rw [Finset.sum_insert fresh] at h
  by_cases eq : own x = y
  · rw [eq,ite_eq_right fresh] at t
    rw [ite_eq_left eq]
    linarith
  · rw [ite_eq_right eq]
    have b := pos x
    split_ifs at t <;> linarith

theorem internal {g a b l s : ℝ} (feas : b ≤ a+s) (pos : 0 ≤ s) :
    max 0 (g-a-l) ≤ max 0 (g-b-l)+s := by
  have u : g-b-l ≤ max 0 (g-b-l) := le_max_right _ _
  have t : 0 ≤ max 0 (g-b-l) := le_max_left _ _
  exact max_le (by linarith) (by linarith)

theorem exitPaid {g a l s : ℝ} (cover : g-a-s ≤ l) (pos : 0 ≤ s) :
    max 0 (g-a-l) ≤ s := max_le pos (by linarith)

theorem screen {u d w a bound : ℝ} (cap : u-d ≤ bound) (drop : bound ≤ u+w-a) :
    a ≤ d+w := by linarith

#print axioms complement
#print axioms maximal
#print axioms safe
#print axioms account
#print axioms limit
#print axioms avoid
#print axioms internal
#print axioms exitPaid
#print axioms screen
end CycleSSSP.Kite
