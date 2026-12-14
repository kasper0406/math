import GrowthSpillRank

/-! The two error estimates use different properties of the fold.
Ordinary trace costs d per matrix. Trace on the small image costs
at most the covariance cutoff times its dimension in aggregate. -/
namespace GrowthSpill
open Matrix GrowthFrame GrowthExact GrowthLow GrowthAlignment GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "W" => Matrix ((ι × ι) × ι) ((ι × ι) × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def Small (d : ℝ) (D : M) := (((d^2:ℝ) : 𝕜) • (1 : M) - Dᴴ * D).PosSemidef

theorem error_trace {J : Type} [Fintype J] (S : Matrix J ι 𝕜) (T : Matrix ι J 𝕜)
    {D : M} {d : ℝ} (hd : 0 ≤ d) (he : Small d D) :
    RCLike.re (S * D * T).trace ≤ d * ‖S‖ * ‖T‖ := by
  have hc : Cap (d^2) Dᴴ := by rw [Cap,conjTranspose_conjTranspose]; exact he
  have hb := rightAction hc Tᴴ
  rw [← conjTranspose_mul,frobenius_norm_conjTranspose,frobenius_norm_conjTranspose,
    ← mul_pow] at hb
  have hu := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp hb
  rw [Matrix.mul_assoc]
  have hv := rectBound S (D*T)ᴴ
  rw [conjTranspose_conjTranspose,frobenius_norm_conjTranspose] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))

theorem ordinary (A B : M) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    {D : M} {d : ℝ} (hd : 0 ≤ d) (he : Small d D) :
    RCLike.re (piece A B D).trace ≤ d := by
  rw [trace_piece,trace_mul_comm A]
  exact (error_trace B A hd he).trans
    ((mul_le_of_le_one_right (mul_nonneg hd (norm_nonneg _)) ha).trans
      (mul_le_of_le_one_right hd hb))

theorem negative (A B : M) (H : W) (hH : H*H=H)
    {D : M} {d : ℝ} (hd : 0 ≤ d) (he : Small d D) :
    -RCLike.re (H*piece A B D).trace ≤
      (d * ‖H*col A‖^2 + d * ‖row B*H‖^2)/2 := by
  have hu := error_trace (-(H*col A)) (row B*H) hd he
  rw [norm_neg, Matrix.neg_mul,Matrix.neg_mul, trace_neg,map_neg,
    ← Matrix.mul_assoc _ (row B) H, trace_mul_cycle,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hH] at hu
  simp only [piece,← Matrix.mul_assoc]
  exact hu.trans (by nlinarith only [mul_nonneg hd (sq_nonneg (‖H*col A‖-‖row B*H‖))])

#print axioms ordinary
#print axioms negative

end
end GrowthSpill
