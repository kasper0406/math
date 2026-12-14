import GrowthFusionLabels
import GrowthFusion

/-! A lower bound for arbitrary rank-limited batches satisfying
a common per-label response. The Fourier case allows unequal amplitudes. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthBatch
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H I J K ρ A G : Type} [RCLike 𝕜] [Fintype H]
  [Fintype I] [Fintype J] [Fintype K] [Fintype ρ] [Fintype A] [Fintype G]

theorem balanced (u : A → ρ → Many 𝕜 H I J K) (S : A → ℝ)
    (hs : ∀ a, 0 ≤ S a) (he : ∀ a h, S a ≤ ∑ p, ‖active (u a) h p‖)
    (m : ℝ) (hm : ∀ a, ((flat (u a)).rank : ℝ) ≤ m) :
    Real.sqrt (Fintype.card H) * Fintype.card H * ∑ a, S a ≤
      Real.sqrt m * ∑ a, growth (u a) := by
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a _ => (labels (u a) (S a) (hs a) (he a)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm a))
    (by unfold growth mass; positivity)

omit [Fintype A] [Fintype I] in
theorem Realizes.rank {χ : G → G → 𝕜} {σ : I → J → K → G}
    {g : G → 𝕜} {u : ρ → Atom 𝕜 I J K} (hu : Realizes χ σ g u)
    {X : I → G} {Y : J → G} {Z : K → G} (hs : Factor χ X Y Z σ)
    (B : Finset G) (hB : ∀ r, r ∉ B → g r = 0) :
    (flat u).rank ≤ B.card := by
  classical
  let L : Matrix I B 𝕜 := Matrix.of fun i r => χ r (X i)
  let R : Matrix B (J × K) 𝕜 := Matrix.of fun r p => (χ r (Y p.1) * χ r (Z p.2)) * g r
  have he : flat u = L * R := by
    ext i ⟨j,k⟩
    rw [flat,Matrix.of_apply,hu i j k,wave,Matrix.mul_apply]
    have hw : (∑ r, χ r (σ i j k) * g r) = ∑ r ∈ B, χ r (σ i j k) * g r :=
      (sum_subset (subset_univ B) fun r _ hr => by rw [hB r hr,mul_zero]).symm
    rw [hw,← sum_attach]
    simp only [L,R,Matrix.of_apply,hs _ _ _ _,mul_assoc,attach_eq_univ]
  rw [he]
  simpa only [Fintype.card_coe] using (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

theorem frequencies (χ : G → G → 𝕜) (X : H × I × J → G) (Y : H × J × K → G)
    (Z : H × K × I → G) (σ : (H × I × J) → (H × J × K) → (H × K × I) → G)
    (hs : Factor χ X Y Z σ) (a₀ : G) (hz : ∀ h i j k, σ (h,i,j) (h,j,k) (h,k,i) = a₀)
    (g : A → G → 𝕜) (u : A → ρ → Many 𝕜 H I J K)
    (hu : ∀ a, Realizes χ σ (g a) (u a))
    (B : A → Finset G) (hB : ∀ a r, r ∉ B a → g a r = 0)
    (m : ℝ) (hm : ∀ a, ((B a).card : ℝ) ≤ m)
    (hunit : 1 ≤ ‖∑ a, wave χ (g a) a₀‖) :
    Real.sqrt (Fintype.card H) * Fintype.card H * Fintype.card (I × J × K) ≤
      Real.sqrt m * ∑ a, growth (u a) := by
  let S a := (Fintype.card (I × J × K) : ℝ) * ‖wave χ (g a) a₀‖
  have he (a : A) (h : H) : S a ≤ ∑ p, ‖active (u a) h p‖ := by
    have hh (p : I × J × K) : active (u a) h p = wave χ (g a) a₀ := by
      rw [active,flat,Matrix.of_apply,hu a _ _ _,hz]
    simp [hh,S]
  have hw : (Fintype.card (I × J × K) : ℝ) ≤ ∑ a, S a := by
    unfold S
    rw [← mul_sum]
    exact le_mul_of_one_le_right (by positivity) (hunit.trans (norm_sum_le _ _))
  apply (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ Real.sqrt (Fintype.card H) * Fintype.card H)).trans
  exact balanced u S (fun a => by unfold S; positivity) he m fun a =>
    (Nat.cast_le.mpr ((hu a).rank hs (B a) (hB a))).trans (hm a)

#print axioms balanced
#print axioms frequencies
end
end GrowthFusion
