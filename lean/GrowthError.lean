import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the residual and trace errors into a scalar growth bound. -/
namespace GrowthError
noncomputable section

/-- The extra charge kE beyond xE absorbs the change of left-hand side.
The square-root term only needs monotonicity. -/
theorem bridge (n R G S E x k : ℝ) (hn : 0 ≤ n) (hg : 0 ≤ G) (he : 0 ≤ E)
    (hS : S ≤ G) (ht : n^3 - S ≤ x * E) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hc : x + Real.sqrt R ≤ (6+Real.sqrt (12*R))*k)
    (h : S - R - Real.sqrt R * E ≤ 3 * Real.sqrt (2*n*G*(G-S)) +
      (6+Real.sqrt (12*R))*(G-S)) :
    let L := G + (x+k)*E
    n^3 ≤ L ∧ n^3 - R ≤ 3 * Real.sqrt (2*n*L*(L-n^3)) +
      (6+Real.sqrt (12*R))*(L-n^3) := by
  intro L
  have hL : G ≤ L := le_add_of_nonneg_right (by positivity)
  have hd : 0 ≤ G - S := sub_nonneg.mpr hS
  have hd' : G - S + k*E ≤ L - n^3 := by unfold L; linarith only [ht]
  have hdd : G - S ≤ L - n^3 := (le_add_of_nonneg_right (by positivity)).trans hd'
  have hs : Real.sqrt (2*n*G*(G-S)) ≤ Real.sqrt (2*n*L*(L-n^3)) := by gcongr
  have hc' := mul_le_mul_of_nonneg_right hc he
  have hb := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 6+Real.sqrt (12*R) by positivity)
  exact ⟨sub_nonneg.mp (hd.trans hdd), by linarith only [h, hs, hc', hb, ht]⟩

private theorem scale (R : ℝ) (hr : 0 ≤ R) :
    3 * Real.sqrt R ≤ Real.sqrt (12*R) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hr]
  linarith only [hr]

theorem bound (n R G S E : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ R) (hg : 0 ≤ G) (he : 0 ≤ E)
    (hS : S ≤ G) (ht : n^3 - S ≤ Real.sqrt (n^3) * E)
    (h : S - R - Real.sqrt R * E ≤ 3 * Real.sqrt (2*n*G*(G-S)) +
      (6+Real.sqrt (12*R))*(G-S)) :
    let L := G + (2*Real.sqrt (n^3)+1)*E
    n^3 ≤ L ∧ n^3 - R ≤ 3 * Real.sqrt (2*n*L*(L-n^3)) +
      (6+Real.sqrt (12*R))*(L-n^3) := by
  have hc : Real.sqrt (n^3) + Real.sqrt R ≤ (6+Real.sqrt (12*R))*(Real.sqrt (n^3)+1) := by
    linarith only [scale R hr, Real.sqrt_nonneg R, Real.sqrt_nonneg (n^3),
      mul_nonneg (Real.sqrt_nonneg (12*R)) (Real.sqrt_nonneg (n^3))]
  rw [show 2*Real.sqrt (n^3)+1 = Real.sqrt (n^3)+(Real.sqrt (n^3)+1) by ring]
  exact bridge n R G S E _ _ hn hg he hS ht (by positivity) (by positivity) hc h

/-- A smaller sufficient charge, with no assertion of optimality. -/
theorem sharp (n R G S E : ℝ) (hn : 0 ≤ n) (_hr : 0 ≤ R) (hg : 0 ≤ G) (he : 0 ≤ E)
    (hS : S ≤ G) (ht : n^3 - S ≤ Real.sqrt (n^3) * E)
    (h : S - R - Real.sqrt R * E ≤ 3 * Real.sqrt (2*n*G*(G-S)) +
      (6+Real.sqrt (12*R))*(G-S)) :
    let L := G + (Real.sqrt (n^3)+(Real.sqrt (n^3)+Real.sqrt R)/(6+Real.sqrt (12*R)))*E
    n^3 ≤ L ∧ n^3 - R ≤ 3 * Real.sqrt (2*n*L*(L-n^3)) +
      (6+Real.sqrt (12*R))*(L-n^3) := by
  refine bridge n R G S E (Real.sqrt (n^3))
    ((Real.sqrt (n^3)+Real.sqrt R)/(6+Real.sqrt (12*R))) hn hg he hS ht
    (by positivity) (by positivity) ?_ h
  rw [mul_div_cancel₀ _ (by positivity)]

theorem exact_trace (n R G E : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ R) (hg : 0 ≤ G) (he : 0 ≤ E)
    (hS : n^3 ≤ G)
    (h : n^3 - R - Real.sqrt R * E ≤ 3 * Real.sqrt (2*n*G*(G-n^3)) +
      (6+Real.sqrt (12*R))*(G-n^3)) :
    let L := G + E
    n^3 ≤ L ∧ n^3 - R ≤ 3 * Real.sqrt (2*n*L*(L-n^3)) +
      (6+Real.sqrt (12*R))*(L-n^3) := by
  have hc : 0 + Real.sqrt R ≤ (6+Real.sqrt (12*R))*1 := by
    linarith only [scale R hr, Real.sqrt_nonneg R]
  simpa only [zero_add, one_mul] using bridge n R G (n^3) E 0 1 hn hg he hS
    (by simp) le_rfl zero_le_one hc h

#print axioms bridge
#print axioms bound
#print axioms sharp
#print axioms exact_trace
end
end GrowthError
