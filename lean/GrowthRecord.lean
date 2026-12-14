import GrowthFractionEntropy

/-! Marginalization of a finite probability law with support, moment
and entropy estimates. Coordinates of mass zero are allowed. -/
namespace GrowthRecord
open Finset GrowthFraction Real
noncomputable section
variable {τ Ω : Type} [Fintype τ] [Fintype Ω] (q : τ × Ω → ℝ)
  (hq : ∑ u, q u = 1) (hq' : ∀ u, 0 ≤ q u)

def mass (t : τ) := ∑ i, q (t,i)

include hq in
theorem total : ∑ t, mass q t = 1 := by rw [Fintype.sum_prod_type] at hq; exact hq

omit [Fintype τ] in
include hq' in
theorem nonneg (t : τ) : 0 ≤ mass q t := sum_nonneg fun i _ => hq' (t,i)

omit [Fintype τ] in
include hq' in
theorem mono (u : τ × Ω) : q u ≤ mass q u.1 :=
  single_le_sum (f:=fun i => q (u.1,i)) (fun _ _ => hq' _) (mem_univ u.2)

omit [Fintype τ] in
theorem projects {f : τ → ℝ} (hf : ∀ u,0 < q u → 0 < f u.1)
    (t : τ) (h : 0 < mass q t) : 0 < f t := by
  by_contra! hle
  have he (i : Ω) : q (t,i) ≤ 0 := not_lt.mp fun hi => hle.not_gt (hf (t,i) hi)
  exact h.not_ge (sum_nonpos fun i _ => he i)

theorem moment (f : τ → ℝ) : ∑ u, q u * f u.1 = ∑ t, mass q t * f t := by
  simp only [Fintype.sum_prod_type (α₁ := τ),mass,Finset.sum_mul]

include hq hq' in
theorem discard : entropy q ≤ entropy (mass q) + log (Fintype.card Ω) := by
  have h := upper (g:=fun u => mass q u.1) hq hq' (fun u => nonneg q hq' u.1)
    (fun u hu => hu.trans_le (mono q hq' u))
  have he : (∑ u : τ × Ω, mass q u.1) = (Fintype.card Ω:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,total q hq,mul_one]
  rw [moment q (fun t => log (mass q t)),he] at h
  unfold entropy
  unfold entropy at h
  linarith

include hq hq' in
theorem label_bound : entropy (mass q) ≤ log (Fintype.card τ) := by
  simpa using upper (g:=fun _ => 1) (total q hq) (nonneg q hq')
    (fun _ => zero_le_one) (fun _ _ => zero_lt_one)

#print axioms discard
#print axioms label_bound
end
end GrowthRecord
