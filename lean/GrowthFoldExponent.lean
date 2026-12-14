import GrowthFoldGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite and asymptotic consequences. Count need only have an upper
exponent. No lower bound on multiplication complexity is assumed. -/
namespace GrowthFold
open Matrix Filter
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem half {x r d : ℝ} (_hx : 1 ≤ x) (_hr : 0 ≤ r) (hs : 2*r ≤ x^3)
    (h : x^5 ≤ r*(x^2+90*d)) : x^5 ≤ 180*r*d := by
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg x),h]

theorem budget {x r d L : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hs : 2*r ≤ x^3)
    (h : x^5 ≤ r*(x^2+90*d)) (hl : r^4 ≤ L*x^9) :
    x^11 ≤ L*(180*d)^4 := by
  have ht := pow_le_pow_left₀ (by positivity) (half hx hr hs h) 4
  apply le_of_mul_le_mul_left _ (show 0 < x^9 by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_right hl (show 0 ≤ (180*d)^4 by positivity)]

theorem asymptotic {J : Type*} {l : Filter J} (x r d : J → ℝ)
    (hx : Tendsto x l atTop) {a : ℝ} (ha : a < 3)
    (hr : ∀ᶠ i in l, 0 ≤ r i)
    (h : ∀ᶠ i in l, (x i)^5 ≤ r i*((x i)^2+90*d i))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, r i ≤ x i ^ (a+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, x i ^ (5-a-ε) ≤ d i := by
  intro ε he
  let b := min (ε/2) ((3-a)/2)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : 0 < 3-a-b := by unfold b; linarith [min_le_right (ε/2) ((3-a)/2)]
  have h₂ : 0 < ε-b := by unfold b; linarith [min_le_left (ε/2) ((3-a)/2)]
  filter_upwards [hr,h,hu b hb,hx.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop h₁).comp hx).eventually (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop h₂).comp hx).eventually (eventually_ge_atTop 180)] with i hi hq hk ht hm hn
  have hp : 0 < x i := by linarith
  change 2 ≤ x i ^ (3-a-b) at hm
  change 180 ≤ x i ^ (ε-b) at hn
  have hs : 2*r i ≤ (x i)^3 := by
    refine (mul_le_mul hm hk hi (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp,show 3-a-b+(a+b)=((3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  have hw := half ht hi hs hq
  have hd : 0 < d i := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hw) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x i ^ (ε-b) * x i ^ (a+b) by positivity)
  rw [← Real.rpow_add hp,← Real.rpow_add hp,show ε-b+(a+b)+(5-a-ε)=((5:ℕ):ℝ) by
    push_cast; ring,Real.rpow_natCast, Real.rpow_add hp (ε-b) (a+b)]
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul hn hk hi (by positivity)) hd.le)

/-- A direct family-level implication for bilinear matrix algorithms.
All sizes, fields and algorithms may vary with the index. -/
theorem family {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Fintype (T j)]
    (A B C : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (C j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, (Fintype.card (T j) : ℝ) ≤
      (Fintype.card (I j) : ℝ) ^ ((9:ℝ)/4+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, (Fintype.card (I j) : ℝ) ^ ((11:ℝ)/4-ε) ≤
      (∑ t, ‖A j t‖ * ‖B j t‖ * ‖C j t‖) - (Fintype.card (I j) : ℝ)^3 := by
  rw [show (11:ℝ)/4 = 5-9/4 by norm_num]
  refine asymptotic _ _ _ hx (by norm_num : (9:ℝ)/4 < 3)
    (Eventually.of_forall fun j => Nat.cast_nonneg _) ?_ hu
  filter_upwards [h,hx.eventually (eventually_ge_atTop 1)] with j hj ht
  exact algorithm (A j) (B j) (C j) ht hj

#print axioms family
#print axioms budget
#print axioms asymptotic

end
end GrowthFold
