import GrowthSignalCore

/-! A nonnegative price table and its squared normalized mass. -/
namespace GrowthSignal
open Matrix GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I U V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]

def row (w : U → V → ℝ) (u : U) := ∑ v, w u v
def col (w : U → V → ℝ) (v : V) := ∑ u, w u v
def total (w : U → V → ℝ) := ∑ u, row w u
def score (w : U → V → ℝ) := ∑ u, ∑ v, (w u v)^2 / (row w u * col w v)

variable (d : U → V → 𝕜) (w : U → V → ℝ) (hd : ∀ u v, ‖d u v‖ ≤ w u v)

def link : Matrix U V 𝕜 := of fun u v =>
  d u v / (↑(Real.sqrt (row w u)) * ↑(Real.sqrt (col w v)))

include hd in
theorem restore (u : U) (v : V) :
    link d w u v * (↑(Real.sqrt (row w u)) * ↑(Real.sqrt (col w v))) = d u v := by
  by_cases hn : d u v = 0
  · simp [link,hn]
  have hp := (norm_pos_iff.mpr hn).trans_le (hd u v)
  have he (u v) := (norm_nonneg _).trans (hd u v)
  have hr : 0 < row w u := hp.trans_le (single_le_sum (fun i _ => he u i) (mem_univ _))
  have hc : 0 < col w v := hp.trans_le (single_le_sum (fun i _ => he i v) (mem_univ _))
  exact div_mul_cancel₀ _ (mul_ne_zero
    (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')
    (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'))

include hd in
theorem link_bound : ‖link d w‖^2 ≤ score w := by
  rw [rowSquare,score]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have he (u v) := (norm_nonneg _).trans (hd u v)
  have hr : 0 ≤ row w u := sum_nonneg fun i _ => he u i
  have hc : 0 ≤ col w v := sum_nonneg fun i _ => he i v
  simp only [link,of_apply,norm_div,norm_mul,div_pow,mul_pow,RCLike.norm_ofReal,sq_abs,
    Real.sq_sqrt hr,Real.sq_sqrt hc]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd u v) 2)
    (mul_nonneg hr hc)

omit [DecidableEq I] in
theorem rescaled (a : U → ℝ) (x : U → I → 𝕜) (ha : ∀ u, 0 ≤ a u)
    (hx : ∀ u, ∑ i, ‖x u i‖^2 ≤ 1) :
    ‖(of fun u i => (Real.sqrt (a u) : 𝕜) * x u i : Matrix U I 𝕜)‖^2 ≤ ∑ u, a u := by
  rw [rowSquare]
  refine sum_le_sum fun u _ => ?_
  simp only [of_apply,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,Real.sq_sqrt (ha u),
    ← Finset.mul_sum]
  exact mul_le_of_le_one_right (ha u) (hx u)

include hd in
/-- Normalized vectors on the two sides of an arbitrary complex or real
coefficient table. The budget may overestimate individual contributions. -/
theorem cover (X : U → I → 𝕜) (Y : V → I → 𝕜)
    (hx : ∀ u, ∑ i, ‖X u i‖^2 ≤ 1) (hy : ∀ v, ∑ i, ‖Y v i‖^2 ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, ∑ u, ∑ v, d u v * (X u i * Y v j) =
      if i=j then (c:𝕜) else 0) :
    (Fintype.card I:ℝ)^3 * c^2 ≤ total w ^2 * score w := by
  have hw (u v) := (norm_nonneg _).trans (hd u v)
  let A : Matrix U I 𝕜 := of fun u i => (Real.sqrt (row w u) : 𝕜) * X u i
  let B : Matrix V I 𝕜 := of fun v j => (Real.sqrt (col w v) : 𝕜) * Y v j
  have ha : ‖Aᵀ‖^2 ≤ total w := by
    rw [frobenius_norm_transpose]
    exact rescaled _ _ (fun u => sum_nonneg fun v _ => hw u v) hx
  have hb : ‖B‖^2 ≤ total w := by
    refine le_trans (rescaled (col w) _ (fun v => sum_nonneg fun u _ => hw u v) hy) ?_
    exact le_of_eq sum_comm
  have hi : Aᵀ * link d w * B = (c:𝕜) • (1 : Matrix I I 𝕜) := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      mul_ite,mul_one,mul_zero,← he]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← restore d w hd u v]
    simp only [A,B,transpose_apply,of_apply]
    ring
  have hw0 := (sq_nonneg _).trans ha
  have hl := link_bound d w hd
  refine (triple _ _ _ hc hi).trans ?_
  exact (mul_le_mul (mul_le_mul ha hl (sq_nonneg _) hw0) hb (sq_nonneg _)
    (mul_nonneg hw0 ((sq_nonneg _).trans hl))).trans_eq (by ring)

#print axioms cover
end
end GrowthSignal
