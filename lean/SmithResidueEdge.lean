import SmithResidueMean

/-! Exact two-ended supporting inequality at a diagonal Smith bond.
The two endpoint maps need only respect the marginal flags modulo
the maximal ideal before the final diagonal change. -/
namespace SmithGauge
open Matrix Finset SmithMixed SmithCompound SmithEndpoints SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem order_of_gibbs {a : ℝ} (ha : 0 < a) {d : Fin n → K}
    {p : Price.Law (Fin n)} (hp : Gibbs v a d p) (i j : Fin n)
    (h : p.w i < p.w j) : v (d i) < v (d j) := by
  by_contra! h'
  rw [hp i,hp j] at h
  exact h.not_ge (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (NNReal.coe_le_coe.mpr h') ha.le) (by positivity))

theorem log_minor {k : ℕ} (a b : Fin n → Kˣ) (M : Matrix (Fin n) (Fin n) K)
    (s : Set.powersetCard (Fin n) k) (hm : 0 < v (compound k M s s)) :
    0 < v (compound k (pair M (scale a) (scale b)) s s) ∧
    Real.log (v (compound k (pair M (scale a) (scale b)) s s)) =
      Real.log (v (compound k M s s)) - (∑ i ∈ s.val, delta v (coeff a) i) -
        ∑ i ∈ s.val, delta v (coeff b) i := by
  have inv (c : Fin n → Kˣ) : (∏ i ∈ s.val, coeff c⁻¹ i) = (∏ i ∈ s.val, coeff c i)⁻¹ := by
    simp [coeff]
  have ha := SmithReduction.prodPos v (coeff a) (fun i => (a i).ne_zero) s.val
  have hb := SmithReduction.prodPos v (coeff b) (fun i => (b i).ne_zero) s.val
  rw [pair_scale,compound_mul,compound_mul,compound_diagonal,compound_diagonal,
    Matrix.mul_diagonal,Matrix.diagonal_mul,inv,inv,map_mul,map_mul,map_inv₀,map_inv₀]
  refine ⟨by positivity,?_⟩
  have ha' := NNReal.coe_pos.mpr ha
  have hb' := NNReal.coe_pos.mpr hb
  have hm' := NNReal.coe_pos.mpr hm
  rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_inv,Real.log_mul
    (mul_ne_zero (inv_ne_zero ha'.ne') hm'.ne') (inv_ne_zero hb'.ne'),
    Real.log_mul (inv_ne_zero ha'.ne') hm'.ne',Real.log_inv,Real.log_inv,
    SmithReduction.logProd v (coeff a) (fun i => (a i).ne_zero),
    SmithReduction.logProd v (coeff b) (fun i => (b i).ne_zero)]
  unfold delta
  ring

theorem balanced_edge (d : Fin n → K) (hd : ∀ i, d i ≠ 0)
    (a : ℝ) (ha : 0 < a) (p : Price.Law (Fin n)) (hp : Gibbs v a d p)
    (U V W Z : Gauge v.valuationSubring n) (x y : Fin n → Kˣ)
    (hu : Adapted p (red v U).val) (hv : Adapted p (red v V).val) :
    logCost v a (diagonal d) - lawCost v p x - lawCost v p y ≤
      logCost v a (pair (diagonal d) (iso v W * scale x * iso v U)
        (iso v Z * scale y * iso v V)) := by
  let M := pair (diagonal d) (iso v U) (iso v V)
  let F := pair M (scale x) (scale y)
  let g (i : Fin n) := delta v d i - delta v (coeff x) i - delta v (coeff y) i
  have hm : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => hd i)
  have he : F.det ≠ 0 := pair_det (pair_det hm _ _) _ _
  have hx (k : ℕ) (s : Set.powersetCard (Fin n) k)
      (hs : ∀ i ∈ s.val, ∀ j ∉ s.val, p.w j < p.w i) :
      0 < v (compound k F s s) ∧
      (∑ i ∈ s.val, g i) ≤ Real.log (v (compound k F s s)) := by
    have h0 := maximal_pair v d hd p s hs
      (fun i hi j hj => order_of_gibbs v ha hp _ _ (hs i hi j hj)) U V hu hv
    have hh : 0 < v (compound k M s s) := h0.symm ▸ SmithReduction.prodPos v d hd s.val
    obtain ⟨hpos,hlog⟩ := log_minor v x y M s hh
    refine ⟨hpos,le_of_eq ?_⟩
    rw [hlog,show v (compound k M s s) = _ from h0,SmithReduction.logProd v d hd]
    simp only [g,delta,sum_sub_distrib]
  obtain ⟨f,hf,hle,hpow⟩ := minor_mean v F he p g hx
  have h := gibbs_support v a ha d f hd hf p hp
  rw [logCost,logCost,pair_mul,pair_mul,power_iso,
    power_presented v a _ _ (SmithIdeal.diagonal_presents v d),hpow a]
  simp only [lawCost,Price.Law.mean,g,mul_sub,sum_sub_distrib] at hle h ⊢
  linarith only [hle,h]

end
end SmithGauge
