import GrowthFoldCertificate
import GrowthAlgorithm

/-! A uniform additive growth gap over the reals and the complexes.
The variable count includes all zero terms. -/
namespace GrowthFold
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "V" => Matrix Unit ι 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜) (g : τ → ℝ)
    (hg : ∀ t, 0 ≤ g t) (ha : ∀ t, ‖A t‖ = 1) (hb : ∀ t, ‖B t‖ = 1)
    (hc : ∀ t, ‖C t‖ = 1) (hid : ∑ t, (g t : 𝕜) • term (A t) (B t) (C t) = 1)
local notation "D" => ((∑ t, g t) - n^3)

include hg ha hb hc hid in
theorem normalized (hn : 1 ≤ n) : n^5 ≤ m * (n^2 + 90*D) := by
  have hr := count A B C g hg hid (by linarith)
  have hd : 0 ≤ D := by
    linarith only [sq_nonneg ‖X g A-Y g B C‖,defectFrame A B C g hg ha hb hc hid]
  obtain ⟨F,hF,ht,hb'⟩ := certificate A B C g hg ha hb hc hid
  have hh : (n^3)^2 - 10*n^3*D ≤ m*(n^3+(72*n+8)*D) := by
    rcases le_total (n^3) (5*D) with h|h
    · refine le_trans (b:=0) ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n^3 by positivity),sq_nonneg (n^3)]
    · refine le_trans (b:=(n^3-5*D)^2) (by nlinarith only [sq_nonneg D])
        ((GrowthSpreadNext.trace_rank F (sub_nonneg.mpr h) ht).trans ?_)
      exact mul_le_mul (Nat.cast_le.mpr hF) hb' (sq_nonneg _) (by positivity)
  have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ n*D by positivity)
  have hu := mul_le_mul_of_nonneg_right hn (show 0 ≤ m*D by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < n by linarith)
  linarith only [he,hu,hh]

theorem raw (hid : ∑ t, term (A t) (B t) (C t) = 1) (hn : 1 ≤ n) :
    n^5 ≤ m * (n^2+90*((∑ t, growth (A t) (B t) (C t))-n^3)) := by
  classical
  let p := fun t => A t ≠ 0 ∧ B t ≠ 0 ∧ C t ≠ 0
  let a := fun t : Subtype p => unitFactor (A t)
  let b := fun t : Subtype p => unitFactor (B t)
  let c := fun t : Subtype p => unitFactor (C t)
  let u := fun t : Subtype p => growth (A t) (B t) (C t)
  obtain ⟨h,h'⟩ := dropZeros A B C
  have he : ∑ t, (u t : 𝕜) • term (a t) (b t) (c t) = 1 :=
    (sum_congr rfl fun t _ => rescale _ _ _ t.property.1 t.property.2.1 t.property.2.2).trans
      (h.trans hid)
  have hu (t) : 0 ≤ u t := by unfold u growth; positivity
  have h₁ (t) : ‖a t‖=1 := unit_norm _ t.property.1
  have h₂ (t) : ‖b t‖=1 := unit_norm _ t.property.2.1
  have h₃ (t) : ‖c t‖=1 := unit_norm _ t.property.2.2
  have hd : 0 ≤ (∑ t,u t)-n^3 := by
    linarith only [defectFrame a b c u hu h₁ h₂ h₃ he,sq_nonneg ‖X u a-Y u b c‖]
  change ∑ t, u t = ∑ t, growth (A t) (B t) (C t) at h'
  rw [← h']
  exact (normalized a b c u hu h₁ h₂ h₃ he hn).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le p)) (by positivity))

theorem algorithm (hn : 1 ≤ n) (h : GrowthAlgorithm.Computes A B C) :
    n^5 ≤ m * (n^2+90*((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖)-n^3)) := by
  simpa only [growth,frobenius_norm_transpose] using
    raw A B (fun t => (C t)ᵀ) (GrowthAlgorithm.coefficients A B C h) hn

#print axioms normalized
#print axioms raw
#print axioms algorithm

end
end GrowthFold
