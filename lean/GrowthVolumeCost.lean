import GrowthVolumeLower

/-! A direction-only obstruction applied to growth-weighted lists. -/
namespace GrowthVolumeLaw
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (A : τ → Matrix ι ι ℂ) (w : τ → ℝ)

open GrowthFusion.Filter
variable (B C : τ → Matrix ι ι ℂ) {p : τ → ℝ} {b : ℝ}
  (hp : Witness A B C p b)
local notation "g" => (fun t => growth (A t) (B t) (C t))

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)

def scaleVol (u : τ → ℝ) (A : τ → M) := vol A (inverse A u)

include hid in
theorem multiplicative (hn : 0 < n) (x y z : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    {k : ℝ} (hk : 0 < k) (hd : ∀ t, 0 < g t → k * g t ≤ x t * y t * z t) :
    (n^3 * k) ^ Fintype.card I ≤ vol A x * vol B y * vol C z := by
  obtain ⟨ha,hb,hc,hs⟩ := GrowthVolumeLaw.lower A B C hid hn x y z hx hy hz hk hd
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (pow_pos hn _).ne' hk.ne',log_pow,Nat.cast_ofNat,
    log_mul (mul_pos ha hb).ne' hc.ne',log_mul ha.ne' hb.ne',Fintype.card_prod,Nat.cast_mul]
  unfold score at hs
  rw [← add_div,← add_div,le_div_iff₀ (by positivity)] at hs
  convert hs using 1
  ring

include hid in
theorem total (hn : 0 < n) :
    (n^3)^Fintype.card I ≤ scaleVol g A * scaleVol g B * scaleVol g C := by
  have he (X : τ → M) (t) : 0 ≤ inverse X g t := by unfold inverse growth; positivity
  have hd (t) (ht : 0 < g t) :
      1 * g t ≤ inverse A g t * inverse B g t * inverse C g t := by
    change 0 < ‖A t‖ * ‖B t‖ * ‖C t‖ at ht
    have hu := pos_of_mul_pos_left ht (by positivity)
    have h₁ := pos_of_mul_pos_left hu (by positivity)
    have h₂ := pos_of_mul_pos_right hu (by positivity)
    have h₃ := pos_of_mul_pos_right ht (by positivity)
    unfold inverse growth
    exact le_of_eq (by field_simp)
  simpa only [mul_one,scaleVol] using multiplicative A B C hid hn _ _ _ (he A) (he B) (he C)
    (by norm_num : (0:ℝ)<1) hd

include hid in
theorem tradeoff (hn : 0 < n) :
    ∃ p, Witness A B C p (3*log n) ∧ 0 ≤ divergence p g ∧
      0 ≤ loss A p ∧ 0 ≤ loss B p ∧ 0 ≤ loss C p ∧
      divergence p g + (loss A p + loss B p + loss C p)/2 ≤ log (∑ t, g t) - 3*log n := by
  obtain ⟨q,hq⟩ := exact_witness A B C hid hn
  exact ⟨q,hq,GrowthVolumeLaw.response A B C hq hn⟩

#print axioms multiplicative
#print axioms total
#print axioms tradeoff

end
end GrowthVolumeLaw
