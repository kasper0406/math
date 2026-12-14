import GrowthConditionalLift

/-! Simultaneous filters selected separately on each wire value. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ Ω κ : Type} [Fintype τ] [Fintype Ω] [Fintype κ] [DecidableEq κ]
  (x y : Ω → τ → Matrix κ Unit ℂ) (u v : τ × Ω → ℝ)
  (g : τ → ℝ) (N : ℝ)
local notation "m" => (Fintype.card Ω : ℝ)
local notation "d" => (Fintype.card κ : ℝ)


variable (q : τ × Ω → ℝ)
  (L M : Ω → Matrix κ κ ℂ)
  (hl : ∀ i, ‖(L i).det‖ = 1) (hm : ∀ i, ‖(M i).det‖ = 1)

def price (a : τ × Ω) := GrowthSlice.cost (x a.2) (y a.2) (L a.2) (M a.2) a.1

theorem aggregate (c : τ × Ω → ℝ) (hr : 0 < m)
    (ht : ∑ a, q a = 1) (hn : ∀ a, 0 ≤ q a)
    {b : ℝ} (hb : ∀ i, b ≤ entropy (fun t => m * q (t,i)) +
      ∑ t, (m * q (t,i)) * log (c (t,i))) :
    b + log m ≤ entropy q + ∑ a, q a * log (c a) := by
  have he (t i) : -(m * q (t,i) * log (m * q (t,i))) + (m * q (t,i))*log (c (t,i)) =
      m * (-(q (t,i)*log (q (t,i))) + q (t,i)*log (c (t,i)) - q (t,i)*log m) := by
    rcases (hn (t,i)).eq_or_lt with h|h
    · simp [← h]
    rw [log_mul hr.ne' h.ne']
    ring
  have ha (i) := hb i
  simp only [entropy,← sum_neg_distrib,← sum_add_distrib,he,← Finset.mul_sum] at ha
  have hh := sum_le_sum (s:=univ) (fun i _ => ha i)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  have hd := le_of_mul_le_mul_left hh hr
  rw [sum_comm,← Fintype.sum_prod_type (fun a : τ × Ω =>
    -(q a * log (q a)) + q a * log (c a) - q a * log m),sum_sub_distrib,
    sum_add_distrib,sum_neg_distrib,← Finset.sum_mul,ht,one_mul] at hd
  exact le_sub_iff_add_le.mp hd

include hl hm in
theorem test (hj : Joint x y u v g N q) (he : N = d*m) :
    (∀ a, 0 < q a → 0 < price x y L M a) ∧
    log (N/GrowthSlice.constant) ≤ entropy q + ∑ a, q a * log (price x y L M a) := by
  have hp : 0 < d*m := he ▸ hj.1.positive
  have hd := pos_of_mul_pos_left hp (Nat.cast_nonneg _)
  have hr := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  have hh (i) := (hj.2 i).1.2.2 (L i) (M i) (hl i) (hm i)
  refine ⟨fun a ha => (hh a.2).1 a.1 (mul_pos hr ha),?_⟩
  have hc := aggregate q (price x y L M) hr hj.1.total hj.1.nonnegative (fun i => (hh i).2)
  rw [he,log_div hp.ne' GrowthSlice.constant_pos.ne',log_mul hd.ne' hr.ne']
  rw [log_div hd.ne' GrowthSlice.constant_pos.ne'] at hc
  linarith

#print axioms aggregate
#print axioms test
end
end GrowthConditional
