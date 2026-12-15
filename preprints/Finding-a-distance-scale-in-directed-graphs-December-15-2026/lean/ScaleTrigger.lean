import Mathlib.Order.Fin.Basic
import ScaleCount
import ScaleProbe
namespace CycleSSSP.Kernel

/-- An ordered list of arc identifiers refines the real comparisons.
The first cyclic prefix has last index j. Its *value* is the ordinary
bottleneck even when j is strictly inside a tie block. -/
theorem first_tied {m : ℕ} (a : Fin m → ℝ) (sorted : Monotone a) (j : Fin m)
    (cyc : (Fin m → Prop) → Prop)
    (mono : ∀ F G, (∀ i, F i → G i) → cyc F → cyc G)
    (yes : cyc (fun i => i ≤ j)) (no : ¬ cyc (fun i => i < j)) :
    ¬cyc (fun i => a i < a j) ∧ cyc (fun i => a i ≤ a j) := by
  constructor
  · intro h
    exact no (mono _ _ (fun i lt => lt_of_not_ge (fun ge => (sorted ge).not_gt lt)) h)
  · exact mono _ _ (fun _ le => sorted le) yes

/-- When the probe threshold is small, every fixed edge is charged to
the strictly cheap graph, even if its own key is tied with the threshold. -/
theorem below_cut {a t B D : ℝ} (pos : 0 < D) (fixed : a ≤ t)
    (early : D*t < B) : a < B/D := by
  rw [lt_div_iff₀ pos, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left fixed pos.le) early

/-- Either a direct test at the most recently accepted threshold suffices,
or the remaining graph is small in terms of the cheap cycle rank. -/
theorem trigger {v e t q f : ℕ} {D B a : ℝ}
    (boundary : t ≤ 2*q) (degree : 3*(v-t) ≤ 2*e)
    (stop : 26*q < v+e+q) (rankBound : D*a < B → e ≤ v+f) :
    B ≤ D*a ∨ v+e+q ≤ 10*f := by
  rcases le_or_gt B (D*a) with h|h
  · exact Or.inl h
  · exact Or.inr (fallback_charge boundary degree (rankBound h) stop)

/-- At the final bottleneck the cycle-mean promise suffices by itself. -/
theorem last_width {μ β B c : ℝ} (pos : 0 < c) (lower : μ ≤ β)
    (promise : B ≤ c*μ) (failed : β ≤ B) :
    β/c ≤ μ ∧ B ≤ (c*c)*(β/c) :=
  width pos promise failed (promise.trans (mul_le_mul_of_nonneg_left lower pos.le))

#print axioms first_tied
#print axioms below_cut
#print axioms trigger
#print axioms last_width
end CycleSSSP.Kernel
