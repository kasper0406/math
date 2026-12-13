import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar estimates for the square projection argument. Metric and spectral
hypotheses are represented by inequalities, including the CAT(0) upper bound
on the squared distance, the directional estimate and the perimeter comparison. -/
namespace SquareProjection

/-- Linear upper bound for a distance, valid for signed error terms. -/
lemma tangent {x D t : ℝ} (hx : 0 < x)
    (h : D^2 ≤ x^2 + 2*x*t) : D ≤ x+t := by
  apply le_of_mul_le_mul_left _ hx
  nlinarith [sq_nonneg (D-x)]

/-- A CAT(0) upper bound and directional estimate on f(a)-f(q) yield a
one-step bound for the unsquared distance. Write fa=f(a), fq=f(q). -/
theorem distanceBound {ε s l D b r B fa fq : ℝ}
    (hε : 0 < ε) (hl : 0 < l) (hs : s = ε^2)
    (hf : fa - fq ≤ ε*l*(-b+r)) (hB : fq ≤ B)
    (hcat : D^2 ≤ (1-s)*(ε*l)^2 + 2*s*fa - 2*s*(1-s)*fq) :
    D ≤ ε*l + s*(-b+r+ε*B/l) := by
  have hs0 : 0 ≤ s := hs.symm ▸ sq_nonneg ε
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*s^2 by positivity)
  have h₃ : ε*l*(ε*B/l) = s*B := by
    calc
      _ = ε*((ε*B/l)*l) := by ring
      _ = s*B := by rw [div_mul_cancel₀ _ hl.ne', hs]; ring
  apply tangent (mul_pos hε hl)
  linarith only [hcat, h₁, h₂, mul_nonneg hs0 (sq_nonneg (ε*l)),
    congrArg (fun x : ℝ => 2*s*x) h₃]

/-- Summing the distance bounds yields a finite perimeter certificate.
The inequality retained here includes the nonnegative ε W improvement. -/
theorem perimeterBound {k : ℕ} {ε s E W δ : ℝ} {D l b : ℕ → ℝ}
    (hs : 0 < s) (hb : ∑ j ∈ Finset.range (4*k), b j = 2*W)
    (hD : ∀ j ∈ Finset.range (4*k), D j ≤ ε*l j + s*(-b j + E))
    (ht : (1-s)*ε*W + s*δ ≥ ε*W - (1/2)*∑ j ∈ Finset.range (4*k), (D j - ε*l j)) :
    W + ε*W ≤ δ + 2*k*E := by
  have hh : ∑ j ∈ Finset.range (4*k), (D j - ε*l j) ≤
      ∑ j ∈ Finset.range (4*k), s*(-b j + E) := by
    apply Finset.sum_le_sum
    intro j hj
    linarith [hD j hj]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh, ht]

/-- A finite family of directional and CAT(0) inequalities together with
the telescoped perimeter inequality. The error r and bound B may vary
across the 4k terms. Only their combined error needs a common bound E. -/
structure Certificate (k : ℕ) (W δ E : ℝ) where
  ε : ℝ
  D : ℕ → ℝ
  l : ℕ → ℝ
  b : ℕ → ℝ
  r : ℕ → ℝ
  B : ℕ → ℝ
  fa : ℕ → ℝ
  fq : ℕ → ℝ
  pos : 0 < ε
  lengths : ∀ j ∈ Finset.range (4*k), 0 < l j
  directional : ∀ j ∈ Finset.range (4*k),
    fa j - fq j ≤ ε*l j*(-b j + r j)
  bound : ∀ j ∈ Finset.range (4*k), fq j ≤ B j
  error : ∀ j ∈ Finset.range (4*k), r j + ε*B j / l j ≤ E
  cat : ∀ j ∈ Finset.range (4*k),
    D j ^ 2 ≤ (1-ε^2)*(ε*l j)^2 + 2*ε^2*fa j - 2*ε^2*(1-ε^2)*fq j
  total : ∑ j ∈ Finset.range (4*k), b j = 2*W
  telescope : (1-ε^2)*ε*W + ε^2*δ ≥
    ε*W - (1/2)*∑ j ∈ Finset.range (4*k), (D j - ε*l j)

/-- Every certificate bounds the possible shortfall by 2 k E. -/
theorem finiteError {k : ℕ} {W δ E : ℝ} (hW : 0 ≤ W)
    (c : Certificate k W δ E) : W ≤ δ + 2*k*E := by
  have hs : 0 < c.ε^2 := pow_pos c.pos _
  have hD : ∀ j ∈ Finset.range (4*k),
      c.D j ≤ c.ε*c.l j + c.ε^2*(-c.b j + E) := by
    intro j hj
    apply (distanceBound c.pos (c.lengths j hj) rfl
      (c.directional j hj) (c.bound j hj) (c.cat j hj)).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith [c.error j hj]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg c.pos.le hW))
    (perimeterBound hs c.total hD c.telescope)

/-- If certificates exist for arbitrarily small errors, the half
perimeter is a lower bound. No uniformity in ε is assumed. -/
theorem projectionBound {k : ℕ} {W δ : ℝ} (hW : 0 ≤ W)
    (cert : ∀ E : ℝ, 0 < E → Nonempty (Certificate k W δ E)) :
    W ≤ δ := by
  by_contra! h
  let E := (W-δ)/(2*(k : ℝ)+1)
  have hc : 0 < 2*(k : ℝ)+1 := by positivity
  have hE : 0 < E := div_pos (sub_pos.mpr h) hc
  obtain ⟨c⟩ := cert E hE
  have he : E*(2*(k : ℝ)+1) = W-δ := div_mul_cancel₀ _ hc.ne'
  linarith [finiteError hW c]

#print axioms tangent
#print axioms distanceBound
#print axioms perimeterBound
#print axioms finiteError
#print axioms projectionBound
end SquareProjection
