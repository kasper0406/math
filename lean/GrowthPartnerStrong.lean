import GrowthPartnerTail

import GrowthPartnerWitness

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype I]
local notation "C" => Matrix I I 𝕜
local notation "Map" => Matrix J (I × I) 𝕜
variable (X Y Z : Matrix J (I × I) 𝕜) (A B D : τ → Matrix I I 𝕜)

variable [Fintype τ]

def Strong (s : Finset τ) (p : τ → ℝ) (m : ℕ) : Prop :=
  ∃ (r c : Fin m → J) (f : Fin m → τ), Function.Injective r ∧ Function.Injective c ∧
    Function.Injective f ∧ (∀ i, f i ∈ s ∧ hit Y Z B D (p (f i)) (f i) (c i)) ∧
    ((table (readout X A)).submatrix r f).det ≠ 0

omit [DecidableEq J] [Fintype J] [Fintype τ] in
theorem convert {s : Finset τ} {m : ℕ} {p : τ → ℝ}
    (h : Matched (readout X A) (retained Y Z B D p) s m) :
    Strong X Y Z A B D s p m := by
  obtain ⟨r,c,f,hr,hc,hf,hu,hd⟩ := h
  refine ⟨r,c,f,hr,hc,hf,fun i => ⟨(hu i).1,?_⟩,hd⟩
  have he := (hu i).2
  simp only [retained,of_apply] at he
  split at he
  · assumption
  · contradiction

variable [DecidableEq I]

theorem strong {s : Finset τ} {d : ℝ} (hd : 0 ≤ d)
    (hx : Bound 1024 X) (hy : Bound 1024 Y) (hz : Bound 1024 Z)
    (h : ‖(X ⊗ₖ (Y ⊗ₖ Z))*block A B D s + (d:𝕜) • diagVec J 𝕜‖^2 ≤
      7 * (d^2 * q/1024)) (p : τ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    ∃ m : ℕ, Strong X Y Z A B D s p m ∧ 7/8*d*q ≤ d*m +
      ∑ t ∈ s, min d (2048*p t*growth (A t) (B t) (D t)) := by
  classical
  have hw : ‖batch (readout X A) (pair Y Z B D) s + (d:𝕜) • (1:M)‖ ≤
      Real.sqrt q * (d/8) := by
    rw [← squeeze_batch]
    apply (squeeze_norm _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply h.trans
    linarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ q by positivity)]
  obtain ⟨m,hm,hu⟩ := witness _ _ (retained Y Z B D p) _ hd hw
  refine ⟨m,convert _ _ _ _ _ _ hm,hu.trans (add_le_add_right (sum_le_sum fun t _ => ?_) _)⟩
  apply min_le_min le_rfl
  exact (mul_le_mul (read_bound X A hx t) (loss Y Z B D hy hz p t (hp t)) (norm_nonneg _)
    (by positivity)).trans_eq (by unfold growth; ring)

#print axioms strong

end
end GrowthPartner
