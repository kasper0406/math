import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-! A chain has positions 0 through d, initially pending in descending order.
The stored excess over the correct distance starts at j. -/
namespace QueueChain

def down (a b : ℕ) := (List.range' a (b-a)).reverse

theorem mem_down {a b j : ℕ} : j ∈ down a b ↔ a ≤ j ∧ j < b := by
  simp only [down, List.mem_reverse, List.mem_range', one_mul]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · intro h
    exact ⟨j-a,by omega,by omega⟩

def drop (j : ℕ) (q : List ℕ) := q.filter (· != j)

def fire (d j : ℕ) (q : List ℕ) :=
  if j < d ∧ j+1 ∉ q then drop j q ++ [j+1] else drop j q

theorem mem_fire {x j d : ℕ} {q : List ℕ} :
    x ∈ fire d j q ↔ (x ∈ q ∧ x ≠ j) ∨ (x = j+1 ∧ j < d) := by
  unfold fire
  split
  · next h => simp [drop,h.1]
  · next h =>
      simp only [drop,List.mem_filter,bne_iff_ne]
      exact ⟨Or.inl,fun e => e.elim id fun ⟨ex,hj⟩ => by
        subst x
        exact ⟨by by_contra hn; exact h ⟨hj,hn⟩,by omega⟩⟩

structure State where
  k : ℕ
  gap : ℕ → ℕ
  q : List ℕ

def start (d : ℕ) : State := ⟨0,id,down 0 (d+1)⟩

def scan (d : ℕ) (s : State) (j : ℕ) : State :=
  ⟨if j = s.k then s.k+1 else s.k,
   fun x => if x = j+1 then s.gap j else s.gap x, fire d j s.q⟩

structure Legal (d : ℕ) (s : State) : Prop where
  limits : ∀ i ∈ s.q, s.k ≤ i ∧ i ≤ d
  live : s.k ≤ d → s.k ∈ s.q
  exactGap : ∀ i, i ≤ d → (s.gap i = 0 ↔ i ≤ s.k)
  bounded : ∀ i, i ≤ d → s.gap i ≤ i
  mono : ∀ i, i < d → s.gap i ≤ s.gap (i+1)
  active : ∀ i, i < d → (i ∈ s.q ↔ s.gap i < s.gap (i+1))

theorem init (d : ℕ) : Legal d (start d) := by
  constructor <;> simp [start,mem_down] <;> intros <;> omega

theorem preserve {d j : ℕ} {s : State} (h : Legal d s) (hj : j ∈ s.q) :
    Legal d (scan d s j) := by
  obtain ⟨lo,hi⟩ := h.limits _ hj
  have cut (hj' : j < d) := (h.active _ hj').mp hj
  constructor
  · intro i hx
    simp only [scan,mem_fire] at hx
    simp only [scan]
    rcases hx with ⟨hp,ne⟩|⟨he,_⟩
    · have hq := h.limits i hp
      split <;> omega
    · split <;> omega
  · intro hx
    simp only [scan] at hx ⊢
    rw [mem_fire]
    by_cases he : j = s.k
    · simp [he] at hx ⊢
      omega
    · simp [he,h.live (lo.trans hi), Ne.symm he]
  · intro i hi'
    simp only [scan]
    have e := h.exactGap i hi'
    have g := h.exactGap j hi
    split_ifs <;> omega
  · intro i hi'
    simp only [scan]
    have e := h.bounded i hi'
    have g := h.bounded j hi
    split <;> omega
  · intro i hi'
    simp only [scan]
    have e := h.mono i hi'
    by_cases hi0 : i = j
    · simp [hi0]
    by_cases hi1 : i = j+1
    · subst i
      simpa using (cut (by omega)).le.trans e
    · simp [hi0,hi1,e]
  · intro i hi'
    simp only [scan,mem_fire]
    by_cases eq : i = j
    · subst i
      simp
    by_cases eq' : i = j+1
    · have z := cut (by omega)
      have m := h.mono i hi'
      subst i
      simp [show j < d by omega, z.trans_le m]
    · simp [eq,eq',h.active _ hi']

def pay (d j : ℕ) := if j < d then 1 else 0

/-- A free selection may touch any pending record whose successor is absent.
A delayed release counts as already pending in this normalized simulation. -/
def Free (s : State) (j : ℕ) := j+1 ∉ s.q

#print axioms init
#print axioms preserve
#print axioms mem_fire
end QueueChain

namespace QueueChain

/-- No pending position precedes its pending successor in a physical FIFO. -/
def Ranked (q : List ℕ) := q.Pairwise (fun i j => j ≠ i+1)

theorem ranked_issue {j : ℕ} {q : List ℕ} (ok : Ranked q) (later : ∀ i ∈ q, j < i) :
    Ranked (q ++ [j]) := by
  refine List.pairwise_append.mpr ⟨ok,by simp,?_⟩
  intro i hi x hx
  obtain rfl : x = j := by simpa using hx
  have := later _ hi
  omega

theorem ranked_fire {q : List ℕ} (ok : Ranked q) (d j : ℕ) : Ranked (fire d j q) := by
  have hd : Ranked (drop j q) := List.Pairwise.filter _ ok
  unfold fire
  split
  · refine List.pairwise_append.mpr ⟨hd,by simp,?_⟩
    intro i hi x hx
    simp [drop] at hi
    simp at hx
    omega
  · exact hd

theorem fifo_free {q : List ℕ} {j : ℕ} (ok : Ranked q) (head : q.head? = some j) :
    j+1 ∉ q := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp head
  have h := (List.pairwise_cons.mp ok).1
  simp only [List.mem_cons]
  rintro (eq|mem)
  · omega
  · exact h _ mem rfl

#print axioms ranked_issue
#print axioms ranked_fire
#print axioms fifo_free
end QueueChain
