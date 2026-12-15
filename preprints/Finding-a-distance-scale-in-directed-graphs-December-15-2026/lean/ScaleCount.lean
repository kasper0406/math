import Mathlib.Tactic.Linarith

/- The permanent arcs form an acyclic directed multigraph. Terminals
are endpoints of arcs whose position relative to the pivot is undecided. -/
namespace CycleSSSP.Kernel

/-- Count vertices by separating terminals and degree-three-or-more
nonterminals. Excess is the ordinary undirected cycle rank. -/
theorem skeleton {v e t q f : ℕ} (boundary : t ≤ 2*q)
    (degree : 3*(v-t) ≤ 2*e) (rankBound : e ≤ v+f) :
    v ≤ 6*q+2*f ∧ e ≤ 6*q+3*f ∧ v+e+q ≤ 13*q+5*f := by
  omega

/-- Improved bound after also discarding isolated terminals from the
degree count by paying for them directly as boundary vertices. The
parameter here counts the terminal vertices incident to a permanent arc. -/
theorem incident {v e t u q f : ℕ} (boundary : t ≤ 2*q)
    (degree : 3*(v-t)+u ≤ 2*e) (rankBound : e+(t-u) ≤ v+f) :
    v ≤ 4*q+2*f ∧ e ≤ 4*q+3*f ∧ v+e+q ≤ 9*q+5*f := by
  omega

theorem fallback_charge {v e t q f : ℕ} (boundary : t ≤ 2*q)
    (degree : 3*(v-t) ≤ 2*e) (rankBound : e ≤ v+f)
    (stop : 26*q < v+e+q) : v+e+q ≤ 10*f := by
  have := (skeleton boundary degree rankBound).2.2
  omega

/-- The active volume is charged before each median test. Each test
discards at least half the unresolved edge identifiers including ties. -/
inductive Shrink : ℕ → ℕ → Prop
  | halt (q : ℕ) : Shrink q 0
  | step {q r s cost : ℕ} : 2*r ≤ q → s ≤ 26*q → Shrink r cost → Shrink q (s+cost)

theorem shrink_sum {q cost : ℕ} (run : Shrink q cost) : cost ≤ 52*q := by
  induction run <;> omega

/-- Deleting an isolated vertex or a leaf and suppressing a vertex
of degree two cannot increase undirected cycle rank. -/
theorem rank_step {n m k n' m' k' f : ℕ} (prior : m+k ≤ n+f)
    (vertex : n = n'+1) (step : (m = m'+1 ∧ k' ≤ k) ∨
      (m = m' ∧ k = k'+1)) : m'+k' ≤ n'+f := by
  omega

#print axioms skeleton
#print axioms incident
#print axioms fallback_charge
#print axioms shrink_sum
#print axioms rank_step
end CycleSSSP.Kernel
