import GrowthPulseWeight

/-! A rank versus leakage inequality for arbitrary additive decoder profiles.
A small number of active anchors is allowed. -/
namespace GrowthPulse.Decoder
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup G]
  (x y : H → H → G) (w : H → H → G → ℝ)
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card G:ℝ)

omit [AddCommGroup G] in
theorem weighted [DecidableEq G] (t : H → G) (f : G → ℝ)
    (hf : ∀ g, 0 ≤ f g) (ht : ∑ g, (f g)^2 ≤ 1) :
    (∑ j, Real.sqrt (f (t j))*f (t j))^2 ≤
      ∑ h, ∑ j, if t j = t h then f (t h) else 0 := by
  let m (d : G) := ∑ j, if t j = d then (1:ℝ) else 0
  have he (u : G → ℝ) : ∑ d, m d * u d = ∑ j, u (t j) := by
    simp only [m,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp
  have hm : (∑ d, (m d * Real.sqrt (f d)) ^ 2) =
      ∑ h, ∑ j, if t j = t h then f (t h) else 0 := by
    calc
      _ = ∑ d, m d * (m d * f d) := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_pow,Real.sq_sqrt (hf d),sq,mul_assoc]
      _ = ∑ h, m (t h) * f (t h) := he (fun d => m d * f d)
      _ = _ := by simp only [m,sum_mul,ite_mul,one_mul,zero_mul]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun d => m d * Real.sqrt (f d)) f
  refine le_trans ?_ ((hb.trans (mul_le_of_le_one_right (by positivity) ht)).trans_eq hm)
  rw [← he (fun g => Real.sqrt (f g)*f g)]
  simp only [mul_assoc,le_refl]

theorem trace_signal [DecidableEq G] [DecidableEq H] (hw : ∀ k l g, 0 ≤ w k l g)
    (he : ∀ k l, ∑ g, (w k l g)^2 ≤ 1) :
    signal x y w ^2 ≤ n^2 * ∑ h, RCLike.re (test x y w h).trace := by
  let f (p : H × H) :=
    ∑ j, Real.sqrt (w p.2 p.1 (x p.1 j + y j p.2)) * w p.2 p.1 (x p.1 j + y j p.2)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  simp only [f,one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type] at hc
  rw [← sq] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simp only [trace,diag_apply,test,slice,of_apply,Fintype.sum_prod_type,map_sum]
  rw [sum_comm (f:=fun h i => ∑ k, ∑ j, RCLike.re
      (if x i j + y j k = x i h + y h k then (w k i (x i h + y h k):ℂ) else 0))]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  refine (weighted (fun j => x i j + y j k) (w k i) (hw k i) (he k i)).trans ?_
  exact sum_le_sum fun h _ => sum_le_sum fun j _ => by split <;> simp

/-- Fourth power of the matched sum of w^(3/2), versus the total squared
weight over all products and the rank cost of the anchored profiles. -/
theorem leakage (hw : ∀ k l g, 0 ≤ w k l g)
    (he : ∀ k l, ∑ g, (w k l g)^2 ≤ 1) :
    signal x y w ^ 4 ≤ n^5 * S * (∑ h, ((slice x y w h).rank:ℝ)) * energy x y w := by
  classical
  by_cases hn : Nonempty H
  · have hs := trace_signal x y w hw he
    have hu : signal x y w ^ 2 / n^2 ≤ ∑ h, RCLike.re (test x y w h).trace := by
      rwa [div_le_iff₀ (by positivity : 0 < n^2),mul_comm]
    have hb := GrowthPulse.joint (test x y w) (by positivity) hu
    have hr : ∑ h, ((test x y w h).rank:ℝ) ≤ S * ∑ h, ((slice x y w h).rank:ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun h _ => by exact_mod_cast rank x y w h
    have hq : (∑ h, ‖test x y w h‖^2) ≤ n * energy x y w := by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s:=univ) (fun h _ => bound x y w h)
    have hv := hb.trans (mul_le_mul hr hq (by positivity) (by positivity))
    rw [div_pow,div_le_iff₀ (by positivity)] at hv
    convert hv using 1 <;> ring
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp [signal]

#print axioms weighted
#print axioms trace_signal
#print axioms leakage
end
end GrowthPulse.Decoder
