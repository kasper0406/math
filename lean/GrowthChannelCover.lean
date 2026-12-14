import GrowthChannel

/-! A trace bound for a table of vector coefficients. -/
namespace GrowthChannel
open Matrix GrowthAlignment GrowthSignal Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {U V J : Type} [Fintype U] [Fintype V] [Fintype J] [DecidableEq J]

variable (X : U → J → ℂ) (B : U → V → J → ℂ) (w : U → V → ℝ)

theorem weighted (hw : ∀ u v, 0 ≤ w u v)
    (hx : ∀ u, ∑ i, ‖X u i‖^2 ≤ 1) (hb : ∀ u v, ∑ i, ‖B u v i‖^2 ≤ w u v ^ 2)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, ∑ u, ∑ v, X u i * B u v j = if i=j then (c:ℂ) else 0) :
    (Fintype.card J:ℝ)^3 * c^2 ≤ total w * score w *
      ∑ v, GrowthSignal.col w v * width B v := by
  obtain ⟨P,hP,hf⟩ := project B
  let A : Matrix U J ℂ := of fun u i => (Real.sqrt (GrowthSignal.row w u) : ℂ) * X u i
  have ha : ‖Aᵀ‖^2 ≤ total w := by
    rw [frobenius_norm_transpose]
    exact rescaled _ _ (fun u => sum_nonneg fun v _ => hw u v) hx
  have hd (i : J) (u v) : ‖B u v i‖ ≤ w u v :=
    le_of_sq_le_sq ((single_le_sum (f:=fun a => ‖B u v a‖^2)
      (fun a _ => sq_nonneg _) (mem_univ i)).trans (hb u v)) (hw u v)
  have hi : Aᵀ * bridge B w * rightSide w P = (c:ℂ) • (1 : Matrix J J ℂ) := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      mul_ite,mul_one,mul_zero,← he]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    conv_rhs => rw [← congrFun (hf u v) j]
    rw [mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← GrowthSignal.restore (fun s t => B s t a) w (hd a) u v]
    simp only [A,bridge,rightSide,transpose_apply,of_apply,RCLike.ofReal_eq_complex_ofReal]
    ring
  have hm := middle B w hw hb
  refine (triple _ _ _ hc hi).trans ?_
  rw [last B w hw P hP]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ha hm (sq_nonneg _) ((sq_nonneg _).trans ha))
    ((sq_nonneg _).trans_eq (last B w hw P hP))

theorem bounded (hw : ∀ u v, 0 ≤ w u v)
    (hx : ∀ u, ∑ i, ‖X u i‖^2 ≤ 1) (hb : ∀ u v, ∑ i, ‖B u v i‖^2 ≤ w u v ^ 2)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, ∑ u, ∑ v, X u i * B u v j = if i=j then (c:ℂ) else 0)
    {d : ℝ} (hd : ∀ v, width B v ≤ d) :
    (Fintype.card J:ℝ)^3 * c^2 ≤ total w ^ 2 * (d * (of w : Matrix U V ℝ).rank) := by
  have h0 : 0 ≤ total w := sum_nonneg fun u _ => sum_nonneg fun v _ => hw u v
  have h1 (v) : 0 ≤ GrowthSignal.col w v := sum_nonneg fun u _ => hw u v
  have h2 : (∑ v, GrowthSignal.col w v * width B v) ≤ total w * d := by
    have hh := sum_le_sum (s:=univ) (fun v _ => mul_le_mul_of_nonneg_left (hd v) (h1 v))
    rw [← Finset.sum_mul,show ∑ v, GrowthSignal.col w v = total w from sum_comm] at hh
    exact hh
  have h3 : 0 ≤ ∑ v, GrowthSignal.col w v * width B v :=
    sum_nonneg fun v _ => mul_nonneg (h1 v) (Nat.cast_nonneg _)
  refine (weighted X B w hw hx hb hc he).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (score_rank w hw) h0) h2 h3
    (mul_nonneg h0 (Nat.cast_nonneg _))).trans_eq (by ring)

#print axioms weighted
#print axioms bounded
end
end GrowthChannel
