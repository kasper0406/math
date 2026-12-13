import SmithVariation

/-!
The scalar tangent inequality for the logarithmic power sum on a Smith edge.
The condition on prefix slopes is used only at strict drops and the endpoint.
-/
namespace SmithTangent
open SmithVariation Finset Real
noncomputable section

/-- A direct supporting inequality for log-sum-exp, in natural logarithms. -/
theorem supporting {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (l x : ℕ → ℝ) :
    (∑ i ∈ range n, weight n p l i * (x i - l i)) ≤
      log (∑ i ∈ range n, exp (p*x i)) / p - log (∑ i ∈ range n, exp (p*l i)) / p := by
  let A := ∑ i ∈ range n, exp (p*l i)
  let B := ∑ i ∈ range n, exp (p*x i)
  have ha : 0 < A := sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')
  have hb : 0 < B := sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')
  have one (i : ℕ) (hi : i ∈ range n) :
      weight n p l i * (x i - l i) * p ≤
        exp (p*x i) / B - exp (p*l i) / A +
        exp (p*l i) / A * (log B - log A) := by
    rw [weight, ite_eq_left (mem_range.mp hi)]
    change exp (p*l i) / A * _ * p ≤ _
    let z := p*x i - p*l i - (log B - log A)
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z)
      (div_pos (exp_pos (p*l i)) ha).le
    have he : exp (p*l i) / A * exp z = exp (p*x i) / B := by
      unfold z
      rw [exp_sub, exp_sub, exp_sub, exp_log ha, exp_log hb]
      have h := exp_pos (p*l i)
      field_simp
    rw [he] at ht
    unfold z at ht
    linarith
  have H := sum_le_sum one
  have ea : (∑ i ∈ range n, exp (p*l i) / A) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ ha.ne'
  have eb : (∑ i ∈ range n, exp (p*x i) / B) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hb.ne'
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ea, eb,
    sub_self, zero_add, one_mul] at H
  rw [← sub_div, le_div_iff₀ hp]
  exact H


/-- The gap form of the edge inequality. Interior ties require no prefix
slope comparison. -/
theorem tangentAtGaps {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (D : ℕ → ℝ → ℝ) (l : ℕ → ℝ) (hl : ∀ i, i+1 < n → l (i+1) ≤ l i)
    (hD : ∀ k ≤ n, DifferentiableWithinAt ℝ (D k) (Set.Ici 0) 0)
    (h0 : D 0 = fun _ => 0) (he : ∀ i < n, inc D i 0 = l i)
    (ht : ∀ i < n, (i+1 = n ∨ l (i+1) < l i) →
      SmithVariation.slope (D (i+1)) ≤ D (i+1) 1 - D (i+1) 0) :
    SmithVariation.slope (edge n p D) ≤ edge n p D 1 - edge n p D 0 := by
  obtain ⟨hw,hg⟩ := weightOrder hn hp l hl
  have hd : SmithVariation.slope (D 0) = 0 := by
    rw [h0]
    simp [SmithVariation.slope]
  let r (k : ℕ) := D k 1 - D k 0 - SmithVariation.slope (D k)
  have hr : r 0 = 0 := by unfold r; rw [hd,h0]; simp
  have hw' := TreeSmith.weightedNonneg n (weight n p l) (fun i => r (i+1) - r i)
    (by simp [weight]) hw (by
      intro i hi hg'
      rw [sum_range_sub r, hr, sub_zero]
      exact sub_nonneg.mpr (ht i hi (hg i hi hg')))
  have hz : (∑ i ∈ range n, exp (p * inc D i 0)) = ∑ i ∈ range n, exp (p * l i) :=
    sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
  have hs : SmithVariation.slope (edge n p D) = ∑ i ∈ range n, weight n p l i *
      (SmithVariation.slope (D (i+1)) - SmithVariation.slope (D i)) :=
    (edgeDeriv hn hp D l hD he).derivWithin (uniqueDiffWithinAt_Ici _)
  rw [hs, edge, edge, hz]
  refine le_trans ?_ (supporting hn hp l (fun i => inc D i 1))
  rw [← sub_nonneg, ← sum_sub_distrib]
  refine hw'.trans_eq ?_
  apply sum_congr rfl
  intro i hi
  rw [← he i (mem_range.mp hi)]
  unfold r inc
  ring

/-- A bound for the edge slope from bounds for the prefix slopes. -/
theorem tangent {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (D : ℕ → ℝ → ℝ) (l : ℕ → ℝ) (hl : ∀ i, i+1 < n → l (i+1) ≤ l i)
    (hD : ∀ k ≤ n, DifferentiableWithinAt ℝ (D k) (Set.Ici 0) 0)
    (h0 : D 0 = fun _ => 0) (he : ∀ i < n, inc D i 0 = l i)
    (ht : ∀ k ≤ n, SmithVariation.slope (D k) ≤ D k 1 - D k 0) :
    SmithVariation.slope (edge n p D) ≤ edge n p D 1 - edge n p D 0 :=
  tangentAtGaps hn hp D l hl hD h0 he (fun i hi _ => ht (i+1) hi)

#print axioms supporting
#print axioms tangentAtGaps
#print axioms tangent
end
end SmithTangent
