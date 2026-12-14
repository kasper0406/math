import GrowthSignalWeight
import GrowthSpreadNextRank

/-! The normalized price score is at most the ordinary real rank.
A zero marginal automatically contributes zero. -/
namespace GrowthSignal
open Matrix GrowthAlignment GrowthFrame Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] (w : U → V → ℝ)
  (hw : ∀ i j, 0 ≤ w i j)

def normalized : Matrix U V ℝ := of fun i j =>
  w i j / (Real.sqrt (row w i) * Real.sqrt (col w j))

include hw in
theorem score_eq : score w = ‖normalized w‖^2 := by
  rw [rowSquare,score]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi : 0 ≤ row w i := sum_nonneg fun v _ => hw i v
  have hj : 0 ≤ col w j := sum_nonneg fun u _ => hw u j
  simp only [normalized,of_apply,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
    Real.sq_sqrt hi,Real.sq_sqrt hj]

include hw in
theorem smooth (x : V → ℝ) :
    ∑ i, (∑ j, normalized w i j * x j)^2 ≤ ∑ j, (x j)^2 := by
  let y j := x j / Real.sqrt (col w j)
  have he (i) : (∑ j, normalized w i j * x j)^2 ≤ ∑ j, w i j * y j ^ 2 := by
    have hr : 0 ≤ row w i := sum_nonneg fun v _ => hw i v
    have hb : (∑ j, w i j*y j)^2 ≤ row w i * ∑ j, w i j * y j ^ 2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw i j)
        (fun j _ => mul_nonneg (hw i j) (sq_nonneg _)) ?_
      intro j _
      exact le_of_eq (by ring)
    have hc : ∑ j, normalized w i j * x j = (∑ j, w i j * y j) / Real.sqrt (row w i) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun j _ => ?_
      simp only [normalized,y,of_apply,div_eq_mul_inv,mul_inv]
      ring
    rw [hc,div_pow,Real.sq_sqrt hr]
    rcases hr.eq_or_lt with hz|hp
    · rw [← hz,div_zero]
      exact sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)
    rwa [div_le_iff₀ hp,mul_comm]
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have hj : 0 ≤ col w j := sum_nonneg fun i _ => hw i j
  rw [← sum_mul]
  change col w j * y j ^ 2 ≤ _
  rw [show y j = x j / _ from rfl,div_pow,Real.sq_sqrt hj]
  rcases hj.eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact sq_nonneg _
  rw [mul_div_cancel₀ _ hp.ne']

theorem rank_normalized : (normalized w).rank ≤ (of w : Matrix U V ℝ).rank := by
  classical
  let A : Matrix U U ℝ := diagonal fun i => (Real.sqrt (row w i))⁻¹
  let B : Matrix V V ℝ := diagonal fun j => (Real.sqrt (col w j))⁻¹
  have he : normalized w = A * of w * B := by
    ext i j
    simp only [A,B,normalized,of_apply,mul_diagonal,diagonal_mul,div_eq_mul_inv,mul_inv]
    ring
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

include hw in
theorem score_rank : score w ≤ ((of w : Matrix U V ℝ).rank:ℝ) := by
  classical
  let M := normalized w
  have he : ‖M * Mᴴ‖^2 ≤ ‖M‖^2 := by
    rw [rowSquare,rowSquare,sum_comm]
    simp only [Matrix.mul_apply,conjTranspose_apply,star_trivial,Real.norm_eq_abs,sq_abs]
    exact sum_le_sum fun i _ => smooth w hw (M i)
  have ht : ‖M‖^2 = RCLike.re (M*Mᴴ).trace := by
    rw [rect_trace,RCLike.ofReal_re]
  have hr := (rank_mul_le_left M Mᴴ).trans (rank_normalized w)
  have hb := (GrowthSpreadNext.trace_rank _ (sq_nonneg _) ht.le).trans
    (mul_le_mul (Nat.cast_le.mpr hr) he (by positivity) (by positivity))
  rw [score_eq w hw]
  rcases (sq_nonneg ‖M‖).eq_or_lt with h|h
  · rw [show ‖normalized w‖^2 = 0 from h.symm]
    positivity
  apply le_of_mul_le_mul_right _ h
  exact (show ‖M‖^2 * ‖M‖^2 = (‖M‖^2)^2 from (sq _).symm).trans_le hb

#print axioms score_rank
end
end GrowthSignal
