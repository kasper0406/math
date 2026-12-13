import GrowthAssembly

/-! Unconditional finite bounds for exact square matrix multiplication.
All real and complex coefficients are allowed. The budget R can include
zero terms. No growth assumptions or estimates are supplied as inputs. -/
namespace GrowthPenalty
open Matrix GrowthExact GrowthFinish Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem specialize {n R D L : ℝ} (hn : 0 < n)
    (h : n^17 ≤ R^2 * (64640000*D)^5) (hL : R^4 ≤ L * n^9) :
    n^25 ≤ L * (64640000*D)^10 := by
  have ht := pow_le_pow_left₀ (show 0 ≤ n^17 by positivity) h 2
  apply le_of_mul_le_mul_left _ (show 0 < n^9 by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_right hL
    (show 0 ≤ (64640000*D)^10 by positivity)]

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

private theorem energy {g : τ → ℝ} {n R : ℝ} (hn : 0 < n)
    (hr : (Fintype.card τ : ℝ) ≤ R) (hg : n^3 ≤ ∑ t,g t)
    (h : n^17 ≤ R^2 * (64640000*((∑ t,g t)-n^3))^5) :
    n^32 ≤ R^2 * (32320000*(R*(∑ t, (g t)^2) - n^6))^5 := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : τ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have hx := hs.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => sq_nonneg _))
  have hz : n^3 * (64640000*((∑ t,g t)-n^3)) ≤ 32320000*(R*(∑ t, (g t)^2) - n^6) := by
    linarith only [hx,sq_nonneg ((∑ t,g t)-n^3)]
  have hd := sub_nonneg.mpr hg
  calc
    n^32 = n^15 * n^17 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n^15)
    _ = R^2 * (n^3 * (64640000*((∑ t,g t)-n^3)))^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 5) (sq_nonneg _)

theorem alternative_complex
    (A B C : τ → Matrix ι ι ℂ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3) :
    let D := ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3)
    (Fintype.card ι : ℝ)^5 ≤ 64640000 * R * D ∨
    (Fintype.card ι : ℝ)^17 ≤ 8000000000000^2 * R^2 * D^5 :=
  GrowthFinish.alternative_complex (fun σ _ => GrowthAssembly.good ι σ)
    A B C hid R hr hn hsmall

theorem penalty_complex
    (A B C : τ → Matrix ι ι ℂ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^17 ≤ R^2 * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^5 := by
  have h := GrowthFinish.alternative_complex (fun σ _ => GrowthAssembly.good ι σ)
    A B C hid R hr hn hsmall
  have hd := sub_nonneg.mpr (GrowthQuantitative.quantitative A B C hid).1
  exact (h.penalty (Nat.cast_pos.mpr hn) hd hsize).trans (le_of_eq (by ring))

theorem nineFourths_complex
    (A B C : τ → Matrix ι ι ℂ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8)
    (L : ℝ) (hL : R^4 ≤ L * (Fintype.card ι : ℝ)^9) :
    (Fintype.card ι : ℝ)^25 ≤ L * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^10 :=
  specialize (Nat.cast_pos.mpr hn) (penalty_complex A B C hid R hr hn hsmall hsize) hL

theorem energy_complex
    (A B C : τ → Matrix ι ι ℂ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^32 ≤ R^2 *
      (32320000*(R*(∑ t, (‖A t‖ * ‖B t‖ * ‖C t‖)^2) - (Fintype.card ι : ℝ)^6))^5 :=
  energy (g := fun t => ‖A t‖ * ‖B t‖ * ‖C t‖) (Nat.cast_pos.mpr hn) hr
    (GrowthQuantitative.quantitative A B C hid).1 (penalty_complex A B C hid R hr hn hsmall hsize)

#print axioms alternative_complex
#print axioms penalty_complex
#print axioms nineFourths_complex
#print axioms energy_complex

theorem alternative_real
    (A B C : τ → Matrix ι ι ℝ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3) :
    let D := ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3)
    (Fintype.card ι : ℝ)^5 ≤ 64640000 * R * D ∨
    (Fintype.card ι : ℝ)^17 ≤ 8000000000000^2 * R^2 * D^5 :=
  GrowthFinish.alternative_real (fun σ _ => GrowthAssembly.good ι σ)
    A B C hid R hr hn hsmall

theorem penalty_real
    (A B C : τ → Matrix ι ι ℝ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^17 ≤ R^2 * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^5 := by
  have h := GrowthFinish.alternative_real (fun σ _ => GrowthAssembly.good ι σ)
    A B C hid R hr hn hsmall
  have hd := sub_nonneg.mpr (GrowthQuantitative.quantitative A B C hid).1
  exact (h.penalty (Nat.cast_pos.mpr hn) hd hsize).trans (le_of_eq (by ring))

theorem nineFourths_real
    (A B C : τ → Matrix ι ι ℝ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8)
    (L : ℝ) (hL : R^4 ≤ L * (Fintype.card ι : ℝ)^9) :
    (Fintype.card ι : ℝ)^25 ≤ L * (64640000 * ((∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) - (Fintype.card ι : ℝ)^3))^10 :=
  specialize (Nat.cast_pos.mpr hn) (penalty_real A B C hid R hr hn hsmall hsize) hL

theorem energy_real
    (A B C : τ → Matrix ι ι ℝ) (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R : ℝ) (hr : (Fintype.card τ : ℝ) ≤ R) (hn : 1 ≤ Fintype.card ι)
    (hsmall : 64 * R ≤ (Fintype.card ι : ℝ)^3)
    (hsize : R^3 ≤ (Fintype.card ι : ℝ)^8) :
    (Fintype.card ι : ℝ)^32 ≤ R^2 *
      (32320000*(R*(∑ t, (‖A t‖ * ‖B t‖ * ‖C t‖)^2) - (Fintype.card ι : ℝ)^6))^5 :=
  energy (g := fun t => ‖A t‖ * ‖B t‖ * ‖C t‖) (Nat.cast_pos.mpr hn) hr
    (GrowthQuantitative.quantitative A B C hid).1 (penalty_real A B C hid R hr hn hsmall hsize)

#print axioms alternative_real
#print axioms penalty_real
#print axioms nineFourths_real
#print axioms energy_real

end
end GrowthPenalty
