import GrowthFilterRanks
import GrowthTransferTriple

/-! Real or complex input coefficients. Filters can still be complex. -/
namespace GrowthTransfer
open Finset Matrix GrowthFraction GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTriple GrowthFilter

variable (A B C : τ → Matrix ι ι 𝕜)
  (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 0 < (Fintype.card ι : ℝ))

def lift (e : 𝕜 →+* ℂ) (F : τ → Matrix ι ι 𝕜) (t : τ) := (F t).map e

include hid hn in
theorem filters (e : 𝕜 →+* ℂ) :
    ∃ p : τ → ℝ, Law (lift e A) (lift e B) (lift e C) p ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  obtain ⟨p,hp⟩ := universal _ _ _ (exact_map e A B C hid) hn
  have hd := ranks _ _ _ hn hp
  exact ⟨p,hp,fun S => ⟨(hd S).1.trans (span e (flat A) S),
    (hd S).2.1.trans (span e (flat B) S),(hd S).2.2.trans (span e (flat C) S)⟩⟩

include hid hn in
theorem cost_bound (e : 𝕜 →+* ℂ) (he : ∀ x, ‖e x‖ = ‖x‖)
    {σ : Type} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hu : ∑ s, w s = 1)
    (f : σ → τ → ℝ) (hf : ∀ s, Test (lift e A) (lift e B) (lift e C) (f s))
    (d : ℝ) (hd : ∀ t, 0 < growth (A t) (B t) (C t) → d ≤ ∑ s, w s * f s t) :
    n^3 * Real.exp d ≤ ∑ t, growth (A t) (B t) (C t) := by
  have hh (t) : growth (lift e A t) (lift e B t) (lift e C t) = growth (A t) (B t) (C t) := by
    simp only [growth,lift,frob e he]
  simp_rw [← hh] at hd ⊢
  exact cover _ _ _ (exact_map e A B C hid) hn w hw hu f hf d hd

#print axioms filters
#print axioms cost_bound

end
end GrowthTransfer
