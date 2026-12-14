import SmithDescentRecipe

/-! The projected cost increases by an additive constant independent
of both the bond dimensions and the physical dimensions. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K L V E : Type} [Field K] [Field L] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0} {φ : K →+* L}
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type}

namespace Recipe
variable (R : Recipe v w φ V E) (T : Tables L owner r Q) (d : ∀ e, Fin (r e) → L)

omit [DecidableEq V] [DecidableEq E] in
theorem power_le (e : E) (a : ℝ) (ha : 0 < a) :
    power v a (diagonal (R.D r d e)) ≤
      R.m * (Real.exp (R.β e)) ^ a * power w a (diagonal (d e)) := by
  rw [power_presented _ _ _ _ (SmithIdeal.diagonal_presents v (R.D r d e)),
    power_presented _ _ _ _ (SmithIdeal.diagonal_presents w (d e)),
    ← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  refine le_trans (b := ∑ _ : Fin R.m, Real.exp (R.β e) ^ a * (w (d e i) : ℝ) ^ a)
    ?_ (le_of_eq (by simp [nsmul_eq_mul]))
  apply sum_le_sum
  intro j _
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  unfold D bunch
  simp only [Equiv.symm_apply_apply]
  exact Real.rpow_le_rpow (by positivity) (R.bond j e _) ha.le

omit [DecidableEq V] [DecidableEq E] in
theorem edge_le (e : E) (a : ℝ) (ha : 0 < a) (hn : diagonal (R.D r d e) ≠ 0) :
    logCost v a (diagonal (R.D r d e)) ≤
      logCost w a (diagonal (d e)) + (R.β e + Real.log R.m / a) := by
  have hp := (power_pos_iff v a ha _).mpr hn
  have hl := R.power_le r d e a ha
  have hm : 0 < (R.m:ℝ) := Nat.cast_pos.mpr R.positive
  have hx : 0 < power w a (diagonal (d e)) :=
    pos_of_mul_pos_right (hp.trans_le hl) (by positivity)
  unfold logCost
  refine le_trans (div_le_div_of_nonneg_right (Real.log_le_log hp hl) ha.le) ?_
  rw [Real.log_mul (by positivity) hx.ne',Real.log_mul hm.ne' (by positivity),
    Real.log_rpow (by positivity),Real.log_exp]
  apply le_of_eq
  field_simp
  ring

variable [∀ x,Fintype (Q x)] (p : E → ℝ)

theorem compare (hp : ∀ e, 0 < p e) (a : ∀ x,Q x)
    (hn : evaluate owner (fun e => r e*R.m) (R.S owner r T) (diagBonds _ (R.D r d)) a ≠ 0) :
    cost v owner (fun e => r e*R.m) p (R.S owner r T) (diagBonds _ (R.D r d)) 1 ≤
      cost w owner r p T (diagBonds _ d) 1 + R.tax p := by
  obtain ⟨ht,hd⟩ := nonzero_data _ _ _ _ a hn
  simp [cost,move,act_one,pair,tax]
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  exact add_le_add (sum_le_sum fun x _ => R.site_le owner r T x (ht x))
    (sum_le_sum fun e _ => R.edge_le r d e _ (hp e) (hd e))

end Recipe
#print axioms Recipe.compare
end
end SmithGauge.Descent
