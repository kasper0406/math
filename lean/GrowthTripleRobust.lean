import GrowthTripleErrorModel

/-! A common subprobability on the original labels of an approximate
formula. Its missing mass is at most the relative Frobenius error. -/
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


omit [Fintype τ] [DecidableEq ι] in
theorem unlabel [DecidableEq τ] (q : Option τ → ℝ)
    (hq : ∀ S, ∑ i ∈ S, q i ≤ aug (flat A) S) (S : Finset τ) :
    ∑ i ∈ S, q (some i) ≤ dim (flat A) S := by
  have he := hq (S.image some)
  rw [sum_image (Option.some_injective τ).injOn,aug,
    ite_eq_right (by simp : none ∉ S.image some)] at he
  have hp : (S.image some).preimage some (Option.some_injective τ).injOn = S := by
    ext i
    rw [mem_preimage]
    simp
  rwa [hp] at he

theorem robust (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    ∃ p : τ → ℝ, 1-ε ≤ (∑ t, p t) ∧ (∑ t, p t) ≤ 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ g t) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  classical
  obtain ⟨q,hA,hB,hC,hq⟩ := aug_common A B C hn hε he
  let p := fun i => q (some i) / n^2
  have hp (S : Finset τ) : n^2 * (∑ i ∈ S, p i) = ∑ i ∈ S, q (some i) := by
    unfold p
    rw [← sum_div,mul_div_cancel₀ _ (by positivity)]
  have hs : q none + n^2 * (∑ i, p i) = n^2 := by
    rw [hp,← Fintype.sum_option q,hA.2.2]
    simp [aug,sq]
  have h0 : q none ≤ n^2 * ε := hq none
  refine ⟨p,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [hs,h0]
  · apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    linarith only [hs,(hA.1 none).1]
  · intro t
    refine ⟨div_nonneg (hA.1 (some t)).1 (by positivity),?_⟩
    rw [show n^3 * p t = q (some t)*n by unfold p; field_simp]
    exact (le_div_iff₀ hn).mp (hq (some t))
  intro S
  rw [hp]
  exact ⟨unlabel A q hA.2.1 S,unlabel B q hB.2.1 S,unlabel C q hC.2.1 S⟩

#print axioms robust
end
end GrowthTriple
