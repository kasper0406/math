import GrowthTripleTune

/-! Quadratic residual penalty with any fixed product multiplier c>1. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem tuned (hn : 0 < n) {ε c : ℝ} (hc : 1 < c)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    ∃ p : τ → ℝ, 1-rate c*ε^2 ≤ (∑ t, p t) ∧ (∑ t, p t) ≤ 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ c*g t) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  classical
  obtain ⟨q,hA,hB,hC,hq⟩ := tuned_common A B C hc hn he
  let p := fun i => q (some i) / n^2
  have hp (S : Finset τ) : n^2 * (∑ i ∈ S, p i) = ∑ i ∈ S, q (some i) := by
    unfold p
    rw [← sum_div,mul_div_cancel₀ _ (by positivity)]
  have hs : q none + n^2 * (∑ i, p i) = n^2 := by
    rw [hp,← Fintype.sum_option q,hA.2.2]
    simp [aug,sq]
  have h0 : q none ≤ rate c * (n^2 * ε^2) := hq none
  refine ⟨p,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [hs,h0]
  · apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [hs,(hA.1 none).1]
  · intro t
    refine ⟨div_nonneg (hA.1 (some t)).1 (by positivity),?_⟩
    rw [show n^3 * p t = q (some t)*n by unfold p; field_simp]
    apply (le_div_iff₀ hn).mp
    rw [mul_div_assoc]
    exact hq (some t)
  intro S
  rw [hp]
  exact ⟨unlabel A q hA.2.1 S,unlabel B q hB.2.1 S,unlabel C q hC.2.1 S⟩

theorem quadratic (hn : 0 < n) {ε : ℝ}
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    ∃ p : τ → ℝ, 1-ε^2 ≤ (∑ t, p t) ∧ (∑ t, p t) ≤ 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ 2*g t) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  have h := tuned A B C hn (by norm_num : (1:ℝ)<2) he
  rwa [show rate 2 = 1 by norm_num [rate],one_mul] at h

#print axioms tuned
#print axioms quadratic
end
end GrowthTriple
