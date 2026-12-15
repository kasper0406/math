import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CycleSSSP.Growth

/-- Two distinct old listed roots in the fiber of every new listed root. -/
theorem halve {P Q : Type} [Fintype P] [Fintype Q] (owner : P → Option Q)
    (a b : Q → P) (ha : ∀ x, owner (a x) = some x)
    (hb : ∀ x, owner (b x) = some x) (ab : ∀ x, a x ≠ b x) :
    2 * Fintype.card Q ≤ Fintype.card P := by
  let code : Bool × Q → P := fun (t,x) => if t then a x else b x
  have inv : ∀ t x, owner (code (t,x)) = some x := by
    intro t x
    cases t <;> simp [code,ha,hb]
  have inj : Function.Injective code := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    have same := (inv t x).symm.trans ((congrArg owner e).trans (inv s y))
    have : x = y := Option.some.inj same
    subst y
    cases t <;> cases s <;> first | rfl | simp [code,ab x,(ab x).symm] at e
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inj

/-- Total excess over cutoff d among the ranks of all nodes of one
binomial tree. Joining promotes the winning root by one rank. -/
def excess (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2 * excess d j + (if d ≤ j then 1 else 0)

theorem exact_excess (d j : ℕ) :
    (j ≤ d → excess d j = 0) ∧ (d ≤ j → 2^d * (excess d j + 1) = 2^j) := by
  induction j with
  | zero =>
    constructor
    · simp [excess]
    · intro h
      simp [excess,show d = 0 by omega]
  | succ j ih =>
    constructor
    · intro h
      simp [excess,show ¬d ≤ j by omega,ih.1 (by omega)]
    · intro h
      by_cases hj : d ≤ j
      · simp only [excess, hj, ↓reduceIte]
        rw [pow_succ (2:ℕ) j,← ih.2 hj]
        ring
      · have : d = j+1 := by omega
        subst d
        simp [excess,ih.1 (by omega)]

/-- k deletions of total rank t from an arbitrary forest of mass m.
The split constructor also covers a sequence of disjoint time slices,
when m is replaced by the sum of their live sizes. -/
inductive Charge (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | tree (j k t : ℕ) (subset : t ≤ d*k + excess d j) : Charge d (2^j) k t
  | empty : Charge d 0 0 0
  | split {m k t m' k' t'} : Charge d m k t → Charge d m' k' t' →
      Charge d (m+m') (k+k') (t+t')

theorem total {d m k t : ℕ} (a : Charge d m k t) :
    2^d*t ≤ 2^d*(d*k) + m := by
  induction a with
  | empty => simp
  | tree j k t sub =>
    have h : 2^d * excess d j ≤ 2^j := by
      rcases le_total j d with h|h
      · simp [(exact_excess d j).1 h]
      · have key := (exact_excess d j).2 h
        rw [mul_add,mul_one] at key
        rw [← key]
        exact Nat.le_add_right _ _
    exact (Nat.mul_le_mul_left (2^d) sub).trans (by rw [mul_add]; omega)
  | split _ _ ih ih' =>
    simp only [mul_add]
    omega

theorem cutoff {d m k t R N : ℕ} (a : Charge d m k t) (cap : m ≤ R*N)
    (scale : R ≤ 2^d) : t ≤ d*k + N := by
  have bound := (total a).trans (Nat.add_le_add_left (cap.trans
    (Nat.mul_le_mul_right _ scale)) _)
  rw [← mul_add] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

#print axioms halve
#print axioms exact_excess
#print axioms total
#print axioms cutoff
end CycleSSSP.Growth
