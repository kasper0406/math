import GrowthEmbedBudget
import GrowthPadding
import GrowthAlgorithm

/-! A barrier to universal bounds on the positive part of the weighted
spectral tail. The input and output algorithms both compute multiplication.
The conclusion allows cancellation between distinct product labels. -/
namespace GrowthEmbed
open Matrix GrowthDual GrowthAlgorithm Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

abbrev Padded (ι τ : Type*) := Bool × Full ι τ

theorem padded_count (ι τ : Type*) [Fintype ι] [DecidableEq ι] [Fintype τ] :
    Fintype.card (Padded ι τ) + 6 =
      2 * (Fintype.card τ + Fintype.card (Option ι)^2 + 3*Fintype.card (Option ι)) := by
  rw [← count, Fintype.card_prod,Fintype.card_bool]
  omega

variable [DecidableEq τ]
local instance paddedDecidable : DecidableEq (Bool × Full ι τ) :=
  @instDecidableEqProd _ _ inferInstance (inferInstance : DecidableEq (Full ι τ))

/-- R bounds the final number of labels. The cutoff is the one used by
`penalty_tail`. A single formula works for all L ≥ 4 at this budget. -/
theorem weighted (A B O : τ → Mat ι) (h : Computes A B O) (R u : ℝ)
    (hr : 5 ≤ (Fintype.card ι : ℝ)) (hu : 0 < u)
    (hR : (Fintype.card (Padded ι τ) : ℝ) ≤ R)
    (hsmall : R ≤ (Fintype.card (Option ι) : ℝ)^3) :
    let N := (Fintype.card (Option ι) : ℝ)^3
    ∃ D F H : Bool × Full ι τ → Mat ι,
      Computes D F (fun t => (H t)ᵀ) ∧
      (∑ t, weights D F H t ≤
        (1+2*u)*((∑ t, ‖A t‖ * ‖B t‖ * ‖O t‖) + (Fintype.card (Full ι τ) : ℝ) -
          (Fintype.card τ : ℝ)) + 4*N) ∧
      ∀ L : ℝ, 4 ≤ L → N/4 <
        ∑ t, weights D F H t * max (RCLike.re (filtered D F H (2*R/N) t ()) - 1/L) 0 := by
  let C := fun t => (O t)ᵀ
  let N := (Fintype.card (Option ι) : ℝ)^3
  have hn : 0 < N := by unfold N; positivity
  have hh : (Fintype.card (Full ι τ) : ℝ) ≤ R/2 := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hR
    linarith
  have he := coefficients A B O h
  have hs := spike_budget A B C he (R/2) hr hh (by linarith)
  rw [show 2*(R/2) = R by ring] at hs
  obtain ⟨D,F,H,h1,h2,h3⟩ := Padding.defeats_tail _ _ _ (exact_full A B C he)
    _ (center_pos A B C hr) u N _ hu hn hs
  refine ⟨D,F,H,?_,?_,?_⟩
  · rw [computes_iff]
    simpa only [transpose_transpose] using h1
  · rw [h2]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc := cost_sharp A B C hr
    simpa only [weights,GrowthExact.growth,C,Matrix.frobenius_norm_transpose] using hc
  · intro L hl
    have hh' := h3 L hl
    rw [← mul_div_assoc] at hh'
    exact hh'

end
end GrowthEmbed
