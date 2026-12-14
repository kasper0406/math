import GrowthPulseMean

/-! Convex mixtures pay a lower bound on weighted leakage, even when
the blocks have arbitrarily small individual probabilities. -/
namespace GrowthPulse.Decoder
open Finset
noncomputable section

variable {H A : Type} [Fintype H] [Fintype A]
local notation "n" => (Fintype.card H:ℝ)

theorem aggregate (B : A → Type) [∀ a, Fintype (B a)] [∀ a, AddCommGroup (B a)]
    (X Y : ∀ a, H → H → B a) (W : ∀ a, H → H → B a → ℝ)
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (ha : n^3*r ≤ ∑ a, q a * matched (X a) (Y a) (W a))
    (hw : ∀ a k l g, 0 ≤ W a k l g)
    (ht : ∀ a k l, ∑ g, (W a k l g)^2 ≤ 1) :
    n^7*r^6 ≤ ∑ a, q a * (budget (X a) (Y a) (W a) * energy (X a) (Y a) (W a)) := by
  by_cases hn : Nonempty H
  · have hpos : 0 < n^3 := by positivity
    let m a := matched (X a) (Y a) (W a) / n^3
    have hm (a) : 0 ≤ m a :=
      div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => hw a _ _ _) hpos.le
    have hb (a) := mean (X a) (Y a) (W a) (hm a)
      (by unfold m; rw [mul_div_cancel₀ _ hpos.ne']) (hw a) (ht a)
    have hu : r ≤ ∑ a, q a * m a := by
      simp only [m,← mul_div_assoc,← sum_div]
      rwa [le_div_iff₀ hpos,mul_comm]
    have hc (z : ℝ) (hz : 0 ≤ z) : r^6 + 6*r^5*(z-r) ≤ z^6 := by
      have hh : 0 ≤ (z-r)^2*(z^4 + 2*z^3*r + 3*z^2*r^2 + 4*z*r^3 + 5*r^4) := by positivity
      linarith only [hh]
    have hd : r^6 ≤ ∑ a, q a * m a ^6 := by
      have hh := sum_le_sum (s:=univ) fun a _ =>
        mul_le_mul_of_nonneg_left (hc _ (hm a)) (hq a)
      simp only [mul_add,mul_sub,mul_left_comm (q _) (6*r^5),sum_add_distrib,
        sum_sub_distrib,← sum_mul,← mul_sum,hs,one_mul] at hh
      exact le_trans (le_add_of_nonneg_right (by
        nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 6*r^5)])) hh
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ n^7)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb a) (hq a)
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp [energy]

#print axioms aggregate
end
end GrowthPulse.Decoder
