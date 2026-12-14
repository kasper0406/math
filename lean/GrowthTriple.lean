import GrowthTripleModel

/-! Every nonzero exact complex multiplication formula admits a
probability law on its original labels. The same law obeys the three
span bounds and the pointwise product-of-norm bound. -/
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


theorem common (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    Compatible (dim (flat A)) (dim (flat B)) (dim (flat C)) (fun t => g t/n) := by
  classical
  exact compatible_of_model (ι × ι) _ _ _ _ (GrowthTriple.rank _) (GrowthTriple.rank _)
    (GrowthTriple.rank _) (fun _ => by unfold growth; positivity) (model A B C hid hn)

theorem certificate (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < n) :
    ∃ p : τ → ℝ, (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ g t) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  obtain ⟨q,hA,hB,hC,hq⟩ := common A B C hid hn
  let p := fun i => q i / n^2
  have he (S : Finset τ) : n^2 * (∑ i ∈ S, p i) = ∑ i ∈ S, q i := by
    unfold p
    rw [← sum_div,mul_div_cancel₀ _ (by positivity)]
  refine ⟨p,?_,?_,?_⟩
  · unfold p
    rw [← sum_div,hA.2.2,full A B C hid hn,div_self (by positivity)]
  · intro t
    refine ⟨div_nonneg (hA.1 t).1 (by positivity),?_⟩
    rw [show n^3 * p t = q t*n by unfold p; field_simp]
    exact (le_div_iff₀ hn).mp (hq t)
  intro S
  rw [he]
  exact ⟨hA.2.1 S,hB.2.1 S,hC.2.1 S⟩

#print axioms common
#print axioms certificate
end
end GrowthTriple
