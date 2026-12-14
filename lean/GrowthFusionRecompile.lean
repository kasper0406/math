import GrowthFusionShared

/-! Rank-sensitive recompilation of the shared-leg transformation. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthGadget GrowthRoute
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H I ρ A : Type} [RCLike 𝕜] [Fintype H] [Fintype I] [DecidableEq I]
  [Fintype ρ] [Fintype A]

omit [DecidableEq I] in
theorem part_growth (v : ρ → Out 𝕜 H I) :
    ∑ h, growth (part h ∘ v) ≤ growth v := by
  unfold growth
  rw [sum_comm]
  exact sum_le_sum fun t _ => sum_part (v t)

/-- The only exact equations are the matched dot products.
Each batch can have arbitrary new product count, first-leg span and coefficients.
The two rank factors concern the resulting tensors, independent of presentation. -/
theorem recompile (v : A → ρ → Out 𝕜 H I) (r : A → ℝ)
    (hr : ∀ a h, ((matched (v a) h).rank : ℝ) ≤ r a)
    (hid : ∀ h, ∑ a, matched (v a) h = 1) :
    ((Fintype.card H : ℝ) * Fintype.card I)^3 ≤
      (∑ a, growth (v a))^2 * ∑ a, r a * (shared (v a)).rank := by
  choose P hp hn using fun a => support (shared (v a))
  let c (p : A × H) := growth (part p.2 ∘ v p.1)
  let d (p : A × H) := lev (P p.1) p.2
  let R (p : A × H) := r p.1
  let t (p : A × H) := min (R p) (c p * d p)
  have hc (p) : 0 ≤ c p := by unfold c growth mass; positivity
  have hd (p) : 0 ≤ d p := norm_nonneg _
  have ht (p : A × H) : 0 ≤ t p :=
    le_min ((Nat.cast_nonneg _).trans (hr p.1 p.2)) (mul_nonneg (hc p) (hd p))
  have hl : (Fintype.card H : ℝ) * Fintype.card I ≤ ∑ p, t p := by
    rw [Fintype.sum_prod_type,sum_comm]
    have he : (Fintype.card H : ℝ) * Fintype.card I = ∑ _ : H, (Fintype.card I : ℝ) := by simp
    rw [he]
    refine sum_le_sum fun h _ => ?_
    exact clip (fun a => matched (v a) h) (fun a => c (a,h) * d (a,h)) r
      (hid h) (fun a => hr a h) (fun a => matched_test (v a) (P a) (hp a) h)
  have hu : ∑ p, c p ≤ ∑ a, growth (v a) := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun a _ => part_growth (v a)
  have he : (∑ p, R p * d p^2) = ∑ a, r a * (shared (v a)).rank := by
    simp only [Fintype.sum_prod_type,R,d,← mul_sum,lev_sq,hn]
  apply (pow_le_pow_left₀ (by positivity) hl 3).trans
  apply (weighted d c t R hd hc ht (fun _ => min_le_left _ _) (fun _ => min_le_right _ _)).trans
  rw [he]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun p _ => hc p) hu 2) ?_
  rw [← he]
  exact sum_nonneg fun p _ => mul_nonneg ((ht p).trans (min_le_left _ _)) (sq_nonneg _)

/-- If both ranks are bounded by the number of input copies per batch,
the penalty depends on the second moment of those batch sizes. -/
theorem sizes (v : A → ρ → Out 𝕜 H I) (k : A → ℕ)
    (hs : ∀ a, (shared (v a)).rank ≤ k a)
    (hr : ∀ a h, (matched (v a) h).rank ≤ k a)
    (hid : ∀ h, ∑ a, matched (v a) h = 1) :
    ((Fintype.card H : ℝ) * Fintype.card I)^3 ≤
      (∑ a, growth (v a))^2 * ∑ a, (k a : ℝ)^2 := by
  apply (recompile v (fun a => (k a : ℝ)) (fun a h => Nat.cast_le.mpr (hr a h)) hid).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine sum_le_sum fun a _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs a)) (Nat.cast_nonneg _)

#print axioms recompile
#print axioms sizes
end
end GrowthFusion
