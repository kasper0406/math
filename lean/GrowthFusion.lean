import GrowthFusionLower

/-! A tradeoff for recomposing a simultaneous Fourier formula in
batches, at arbitrary output rank and with arbitrary new rows. -/
namespace GrowthFusion
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 G I J K A ρ : Type} [RCLike 𝕜] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype ρ] {χ : G → G → 𝕜}

def Factor (χ : G → G → 𝕜) (X : I → G) (Y : J → G) (Z : K → G)
    (σ : I → J → K → G) : Prop :=
  ∀ r i j k, χ r (σ i j k) = χ r (X i) * (χ r (Y j) * χ r (Z k))

/-- Individual bound permitting arbitrary, even unequal, weights. -/
theorem Frame.batch (hc : Frame χ) (X : I → G) (Y : J → G) (Z : K → G)
    (hx : Function.Injective X) (hy : Function.Injective Y) (σ : I → J → K → G)
    (hs : Factor χ X Y Z σ) (g : G → 𝕜) (u : ρ → Atom 𝕜 I J K) (hu : Realizes χ σ g u)
    (b : ℝ) (hb : 0 ≤ b) (hg : ∀ r, ‖g r‖ ≤ b) (B : Finset G)
    (hB : ∀ r, r ∉ B → g r = 0) (L : ℝ) :
    (L * Fintype.card G - deficit σ L * B.card) * (∑ r, ‖g r‖^2) ≤
      b * ((Fintype.card G : ℝ) * Real.sqrt (Fintype.card K)) * growth u :=
  (hc.lower σ L g B hB).trans (hc.upper X Y Z hx hy σ hs g u hu b hb hg)

/-- The total budget only needs one normalized coefficient. All active
frequencies in each batch have the same modulus. They may overlap. -/
theorem Frame.fusion (hc : Frame χ) (X : I → G) (Y : J → G) (Z : K → G)
    (hx : Function.Injective X) (hy : Function.Injective Y) (σ : I → J → K → G)
    (hs : Factor χ X Y Z σ) (g : A → G → 𝕜) (u : A → ρ → Atom 𝕜 I J K)
    (hu : ∀ a, Realizes χ σ (g a) (u a))
    (b : A → ℝ) (hb : ∀ a, 0 < b a) (hg : ∀ a r, ‖g a r‖ = b a ∨ g a r = 0)
    (B : A → Finset G) (hB : ∀ a r, r ∉ B a → g a r = 0)
    (m : ℝ) (hm : ∀ a, ((B a).card : ℝ) ≤ m)
    (a₀ : G) (hunit : 1 ≤ ‖∑ a, wave χ (g a) a₀‖) (L : ℝ) :
    L * Fintype.card G - deficit σ L * m ≤
      (Fintype.card G : ℝ) * Real.sqrt (Fintype.card K) * ∑ a, growth (u a) := by
  let c := L * Fintype.card G - deficit σ L * m
  have hd : 0 ≤ deficit σ L := sum_nonneg fun _ _ => le_max_right _ _
  have hn : 1 ≤ ∑ a, ∑ r, ‖g a r‖ := by
    refine hunit.trans ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
    unfold wave
    exact (norm_sum_le _ _).trans (by simp [hc.unit])
  by_cases hp : 0 ≤ c
  · apply (le_mul_of_one_le_right hp hn).trans
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun a _ => ?_
    have hga (r : G) : ‖g a r‖ ≤ b a := by
      rcases hg a r with h|h
      · exact le_of_eq h
      · rw [h,norm_zero]; exact (hb a).le
    have hw : b a * ∑ r, ‖g a r‖ = ∑ r, ‖g a r‖^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rcases hg a r with h|h <;> simp [h,sq]
    apply le_of_mul_le_mul_left _ (hb a)
    rw [mul_left_comm,hw,← mul_assoc (b a)]
    apply le_trans _ (hc.batch X Y Z hx hy σ hs (g a) (u a) (hu a) (b a)
      (hb a).le hga (B a) (hB a) L)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hm a) hd) _) (by positivity)
  · apply (lt_of_not_ge hp).le.trans
    unfold growth mass
    positivity

#print axioms Frame.batch
#print axioms Frame.fusion
end
end GrowthFusion
