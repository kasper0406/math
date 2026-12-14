import GrowthRecord

/-! A joint law on products and wires. Two reference measures with
common price marginal charge the same conditional samples. -/
namespace GrowthRecord
open Finset GrowthFraction Real
noncomputable section
variable {τ Ω : Type} [Fintype τ] [Fintype Ω] (q u v : τ × Ω → ℝ)
  (g : τ → ℝ) (N : ℝ)
local notation "G" => (∑ t, g t)

def gap (z : τ × Ω → ℝ) := log (∑ t, g t) - entropy q - ∑ a, q a * log (z a)

structure Budget : Prop where
  positive : 0 < N
  total : ∑ a, q a = 1
  nonnegative : ∀ a, 0 ≤ q a
  capped : ∀ a, N * q a ≤ 1
  left : ∀ a, 0 ≤ u a
  right : ∀ a, 0 ≤ v a
  first : ∀ t, ∑ i, u (t,i) = g t
  second : ∀ t, ∑ i, v (t,i) = g t
  paid : ∀ a, (N*q a)^2 ≤ u a * v a

variable {q u v g N} (h : Budget q u v g N)
include h
theorem support (a) (ha : 0 < q a) : 0 < u a ∧ 0 < v a := by
  have hh := (sq_pos_of_pos (mul_pos h.positive ha)).trans_le (h.paid a)
  exact ⟨pos_of_mul_pos_left hh (h.right a),pos_of_mul_pos_right hh (h.left a)⟩

theorem charges (t : τ) : N * mass q t ≤ g t := by
  have hh (i : Ω) : N*q (t,i) ≤ (u (t,i)+v (t,i))/2 := by
    apply le_of_sq_le_sq _ (by have := h.left (t,i); have := h.right (t,i); positivity)
    exact (h.paid _).trans (by nlinarith only [sq_nonneg (u (t,i)-v (t,i))])
  unfold mass
  rw [Finset.mul_sum]
  have he := sum_le_sum (s:=univ) (fun i _ => hh i)
  rwa [← sum_div,sum_add_distrib,h.first,h.second,add_self_div_two] at he

theorem paired :
    0 ≤ gap q g u ∧ 0 ≤ gap q g v ∧
      gap q g u + gap q g v ≤ 2*(log G-log N) := by
  have ha := upper h.total h.nonnegative h.left (fun a hq => (support h a hq).1)
  have hb := upper h.total h.nonnegative h.right (fun a hq => (support h a hq).2)
  rw [Fintype.sum_prod_type u] at ha
  rw [Fintype.sum_prod_type v] at hb
  simp_rw [h.first] at ha
  simp_rw [h.second] at hb
  have hc (a) : 2 * (q a * log N + q a * log (q a)) ≤
      q a * log (u a) + q a * log (v a) := by
    rcases (h.nonnegative a).eq_or_lt with he|hp
    · simp [← he]
    obtain ⟨hu,hv⟩ := support h a hp
    have hh := log_le_log (sq_pos_of_pos (mul_pos h.positive hp)) (h.paid a)
    rw [log_pow,log_mul h.positive.ne' hp.ne',log_mul hu.ne' hv.ne',Nat.cast_ofNat] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hp.le]
  have hd := sum_le_sum (s:=univ) (fun a _ => hc a)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.sum_mul,h.total] at hd
  unfold gap
  unfold entropy at *
  exact ⟨by linarith,by linarith,by linarith⟩

theorem uncertainty :
    log N - log (Fintype.card τ) ≤ entropy q - entropy (mass q) ∧
    log (Fintype.card Ω) - (entropy q - entropy (mass q)) ≤
      log (Fintype.card Ω) + log (Fintype.card τ) - log N := by
  have he : log N ≤ entropy q := by
    simpa using lower (c:=fun _ => 1) h.positive h.total (fun a => ⟨h.nonnegative a,h.capped a⟩)
  have hm := label_bound q h.total h.nonnegative
  constructor <;> linarith

#print axioms charges
#print axioms paired
#print axioms uncertainty
end
end GrowthRecord
