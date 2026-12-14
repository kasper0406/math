import GrowthSpillSpectrum

/-! Spectral tests that start from exact correctness on input matrices.
The operator errors in these statements are relative to the original
Frobenius norms. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

open GrowthTurn

variable (A B O : τ → Matrix ι ι 𝕜)
    (h : GrowthAlgorithm.Computes A B O) (S : τ → Finset ι) (d : τ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (he : ∀ t, ∀ i ∉ S t, sigma (A t) i ≤ d t)

def budget (S : τ → Finset ι) : ℝ := ∑ t, (Finset.card (S t):ℝ)
def error (d : τ → ℝ) := ∑ t, ‖A t‖ * ‖B t‖ * ‖O t‖ * d t
def price := ∑ t, ‖A t‖ * ‖B t‖ * ‖O t‖

theorem error_le {z : ℝ} (hz : ∀ t, d t ≤ z) : error A B O d ≤ price A B O*z := by
  rw [price,Finset.sum_mul]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hz t) (by positivity)

include h hd he in
theorem algorithm (hn : 0 < n) (hs : 2*budget S ≤ n^3) :
    n^5 ≤ 4*(3*n^2+8*budget S)*error A B O d := by
  have hh := rotate _ _ _ (GrowthAlgorithm.coefficients A B O h)
  have hc := weighted _ _ _ hh S d hd he hn hs
  have hz : error A B O d = ∑ t, growth (B t) (O t)ᵀ (A t) * d t := by
    refine sum_congr rfl fun t _ => ?_
    rw [growth,frobenius_norm_transpose]
    ring
  rw [hz]
  exact hc

include h hd he in
theorem capped (hn : 0 < n) {m : ℝ} (hm : n^2 ≤ m)
    (hs : budget S ≤ m) (hr : 2*m ≤ n^3) :
    n^5 ≤ 44*m*error A B O d := by
  have hu := algorithm A B O h S d hd he hn (by linarith)
  have hp : 0 ≤ error A B O d := sum_nonneg fun t _ => mul_nonneg (by positivity) (hd t)
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hp)

include h hd he in
theorem one (hn : 0 < n) (hs : ∀ t, (S t).card ≤ 1) (hr : 2*(Fintype.card τ:ℝ) ≤ n^3) :
    n^5 ≤ 44*Fintype.card τ*error A B O d := by
  have hm := GrowthFold.count A B (fun t => (O t)ᵀ) (fun _ => 1)
    (fun _ => zero_le_one) (by simpa using GrowthAlgorithm.coefficients A B O h) hn
  apply capped A B O h S d hd he hn hm _ hr
  exact (sum_le_sum (fun t _ => Nat.cast_le.mpr (hs t))).trans (by simp)

#print axioms algorithm
#print axioms capped
#print axioms one

end
end GrowthSpill
