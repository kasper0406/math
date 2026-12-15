import Mathlib.Tactic.Linarith

namespace DelayRail
/-- If the maximum of the first half on one rail wins, traversing
that half clears the release dates on the opposite receiving half. -/
theorem launch {h₁ h₂ : ℕ} (a b : ℕ → ℕ)
    (pa : ∀ i, a i ≤ h₁) (pb : ∀ i, b i ≤ h₂) :
    (∀ i, b i ≤ h₁) ∨ ∀ i, a i ≤ h₂ := by
  rcases le_total h₁ h₂ with l|l
  · exact Or.inr fun i => (pa i).trans l
  · exact Or.inl fun i => (pb i).trans l

theorem short_path (N j i : ℕ) (hj : j < N) (t : i ≤ j) :
    8*N-i-j = j + (8*N-3*j) + (j-i) := by omega

theorem drops (N i j k : ℕ) (ord : i ≤ j) (better : j < k) (last : k < N) :
    8*N-i-k < 8*N-i-j := by omega

theorem no_return (N i j : ℕ) (a : i < N) (b : j < N) :
    9*N < (8*N-3*i)+(8*N-3*j) := by omega

/-- A packet at j has to reach i by its release plus the sum of the
intervening waits, or be superseded. -/
theorem delivery {d start last b next : ℕ} (first : start ≤ d)
    (bound : next ≤ max (start+1) (last+b)) (prior : last ≤ start)
    (pos : 0 < b) : next ≤ d+b := by omega

/-- A dyadic piece has input spread at most twice its nominal size.
The other periods add at most three times that size. The first
receiver has period p at least size/k. -/
theorem piece_cost {count p k size : ℕ} (pos : 0 < p)
    (spread : count*p ≤ 2*size+3*size+p+p)
    (budget : size ≤ k*p) : count ≤ 5*k+2 := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 2]
  omega

/-- At each positive binary scale at most N positions times a
unit of mass are accounted for before division by k. -/
theorem periods {N k mass : ℕ} (pos : 0 < k)
    (raw : k*mass ≤ k*N + (k+1)*N) : mass ≤ 3*N := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have b : N ≤ k*N := by simpa using Nat.mul_le_mul_right N pos
  rw [Nat.add_mul,one_mul] at raw
  rw [← Nat.mul_assoc,Nat.mul_comm k 3,Nat.mul_assoc]
  omega

#print axioms launch
#print axioms short_path
#print axioms drops
#print axioms no_return
#print axioms delivery
#print axioms piece_cost
#print axioms periods
end DelayRail
