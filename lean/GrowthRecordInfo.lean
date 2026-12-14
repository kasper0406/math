import GrowthRecordPair

/-! A product reference pays the conditional mutual information
in addition to the divergence of its label marginal. -/
namespace GrowthRecord
open Finset GrowthFraction Real
noncomputable section
variable {τ α β : Type} [Fintype τ] [Fintype α] [Fintype β]
    (q : τ × α × β → ℝ) (hq : ∑ u, q u = 1) (hq' : ∀ u, 0 ≤ q u)


theorem marginal {f : τ × α → ℝ} (hf : ∑ u, f u = 1) (hf' : ∀ u, 0 ≤ f u)
    (a : τ → α → ℝ) (ha : ∀ t i, 0 ≤ a t i) (hs : ∀ t, ∑ i, a t i ≤ 1)
    (hp : ∀ u,0 < f u → 0 < a u.1 u.2) :
    entropy f + ∑ u, f u * log (a u.1 u.2) ≤ entropy (mass f) := by
  let r (u : τ × α) := mass f u.1 * a u.1 u.2
  have hh (u) (h : 0 < f u) := h.trans_le (mono f hf' u)
  have he := upper hf hf' (g:=r) (fun u => mul_nonneg (nonneg f hf' _) (ha _ _))
    (fun u h => mul_pos (hh u h) (hp u h))
  have hs' : ∑ u, r u ≤ 1 := by
    rw [Fintype.sum_prod_type,← total f hf]
    refine sum_le_sum fun t _ => ?_
    simp only [r,← Finset.mul_sum]
    exact mul_le_of_le_one_right (nonneg f hf' _) (hs t)
  have hc (u) : f u * log (r u) = f u * log (mass f u.1) + f u * log (a u.1 u.2) := by
    rcases (hf' u).eq_or_lt with h|h
    · simp [← h]
    unfold r
    rw [log_mul (hh u h).ne' (hp u h).ne',mul_add]
  simp only [hc,sum_add_distrib] at he
  rw [moment f (fun t => log (mass f t))] at he
  have hl := log_nonpos (sum_nonneg (fun u _ => show 0 ≤ r u from
    mul_nonneg (nonneg f hf' _) (ha _ _))) hs'
  unfold entropy at *
  linarith

variable (a : τ → α → ℝ) (b : τ → β → ℝ)
  (ha : ∀ t i, 0 ≤ a t i) (hb : ∀ t j, 0 ≤ b t j)
  (hs : ∀ t, ∑ i, a t i ≤ 1) (hr : ∀ t, ∑ j, b t j ≤ 1)
  (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t)

def product (u : τ × α × β) := g u.1 * (a u.1 u.2.1 * b u.1 u.2.2)

include hq hq' ha hb hs hr hg in
theorem information (hp : ∀ u,0 < q u → 0 < product a b g u) :
    dependence q + (log (∑ t,g t) - entropy (mass q) - ∑ t, mass q t * log (g t))
       ≤ gap q g (product a b g) := by
  have he (u) (h : 0 < q u) :
      0 < g u.1 ∧ 0 < a u.1 u.2.1 ∧ 0 < b u.1 u.2.2 := by
    have hc := pos_of_mul_pos_right (hp u h) (hg _)
    exact ⟨pos_of_mul_pos_left (hp u h) (mul_nonneg (ha _ _) (hb _ _)),
      pos_of_mul_pos_left hc (hb _ _),pos_of_mul_pos_right hc (ha _ _)⟩
  have h1 := marginal (totals q hq).1 (fun _ => sum_nonneg fun _ _ => hq' _) a ha hs
    (by
      rintro ⟨t,i⟩ hi
      by_contra! h
      exact hi.not_ge (sum_nonpos fun j _ => not_lt.mp fun hj =>
        h.not_gt (he (t,i,j) hj).2.1))
  have h2 := marginal (totals q hq).2 (fun _ => sum_nonneg fun _ _ => hq' _) b hb hr
    (by
      rintro ⟨t,j⟩ hj
      by_contra! h
      exact hj.not_ge (sum_nonpos fun i _ => not_lt.mp fun hi =>
        h.not_gt (he (t,i,j) hi).2.2))
  rw [show mass (fst q) = mass q from funext (rows q)] at h1
  rw [show mass (snd q) = mass q from funext (cols q)] at h2
  have hh (u) : q u * log (product a b g u) =
      q u * log (g u.1) + (q u * log (a u.1 u.2.1) + q u * log (b u.1 u.2.2)) := by
    rcases (hq' u).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨h0,h1',h2'⟩ := he u h
    rw [product,log_mul h0.ne' (mul_pos h1' h2').ne',log_mul h1'.ne' h2'.ne',mul_add,mul_add]
  unfold dependence gap
  simp only [hh,sum_add_distrib]
  rw [moment q (fun t => log (g t)),on_fst q (fun u => log (a u.1 u.2)),
    on_snd q (fun u => log (b u.1 u.2))]
  linarith

#print axioms marginal
#print axioms information
end
end GrowthRecord
