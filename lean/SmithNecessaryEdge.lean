import SmithNecessaryDef
import SmithGaugeTime

/-! A residue change preserving the probability flag lifts to an isometry
of the bond. Along subsequent diagonal changes the edge has an exact
partition function, with first derivative given by the fixed Gibbs law. -/
namespace SmithGauge
open Matrix Finset SmithMixed SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem lift_adapted {a : ℝ} (ha : 0 < a) {d : Fin n → K} (hd : ∀ i, d i ≠ 0)
    {p : Price.Law (Fin n)} (hp : Gibbs v a d p)
    (M : Gauge (Residue v) n) (hu : Adapted p M.val) :
    ∃ U W : Gauge v.valuationSubring n, red v U = M ∧
      diagonal d * (iso v U).inv = (iso v W).inv * diagonal d := by
  obtain ⟨U,hr,hz⟩ := lift_red v M.val hu.1
  let c := fun i => Units.mk0 _ (hd i)
  have hc (i j : Fin n) (h : U.val i j ≠ 0) :
      v (c i : K) ≤ v (c j : K) := by
    change v (d i) ≤ v (d j)
    by_contra! hlt
    have hh := hu.2 i j (hz i j h)
    rw [hp i, hp j] at hh
    have hz' : 0 < ∑ k, (v (d k) : ℝ)^a := sum_pos
      (fun k _ => Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd k))) _)
      ⟨i,mem_univ i⟩
    exact (Real.rpow_lt_rpow (by positivity) (NNReal.coe_lt_coe.mpr hlt) ha).not_ge
      ((div_le_div_iff_of_pos_right hz').mp hh)
  obtain ⟨W,hw⟩ := permute_scale v c (Equiv.refl _) U hc
  change iso v W * scale c = scale c * iso v U at hw
  have he : scale c * (iso v U)⁻¹ = (iso v W)⁻¹ * scale c := by
    apply mul_left_cancel (a := iso v W)
    rw [← mul_assoc, hw, mul_inv_cancel_right, mul_inv_cancel_left]
  exact ⟨U,W,Units.ext hr,congrArg Units.val he⟩

def tilt (a : ℝ) (d : Fin n → K) (z : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ i, (v (d i) : ℝ)^a * Real.exp (t * (-a * z i))) / a

theorem tilt_zero (a : ℝ) (d : Fin n → K) (z : Fin n → ℝ) :
    tilt v a d z 0 = logCost v a (diagonal d) := by
  rw [logCost, power_presented v a _ _ (SmithIdeal.diagonal_presents v d)]
  simp [tilt]

theorem tilt_derivative {a : ℝ} (ha : 0 < a) {d : Fin n → K} (hd : ∀ i, d i ≠ 0)
    {p : Price.Law (Fin n)} (hp : Gibbs v a d p) (z : Fin n → ℝ) :
    HasDerivAt (tilt v a d z) (-(p.mean z)) 0 := by
  have hn : Nonempty (Fin n) := by
    by_contra! h
    have h' := p.total
    simp at h'
  let w (i : Fin n) := (v (d i) : ℝ)^a
  have hw : 0 < ∑ i, w i := sum_pos
    (fun i _ => Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))) _)
    univ_nonempty
  have hf (i : Fin n) (_ : i ∈ univ) :
      HasDerivAt (fun t => w i * Real.exp (t * (-a * z i))) (w i * (-a * z i)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (-a*z i)).exp.const_mul (w i))
  have hs := HasDerivAt.fun_sum hf
  have h := (hs.log (by simpa using hw.ne')).div_const a
  simp only [zero_mul,Real.exp_zero,mul_one] at h
  convert h using 1
  · rfl
  rw [Price.Law.mean,← sum_neg_distrib, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [hp i]
  change -(w i / (∑ j, w j) * z i) = _
  field_simp

theorem tilt_eq (a : ℝ) (d : Fin n → K) (z : Fin n → ℝ)
    (U W : Gauge v.valuationSubring n)
    (he : diagonal d * (iso v U).inv = (iso v W).inv * diagonal d)
    (t : ℝ) (c : Fin n → Kˣ) (hc : ∀ i, Real.log (v (c i : K)) = t * z i) :
    logCost v a (diagonal d * (scale c * iso v U).inv) = tilt v a d z t := by
  let f (i : Fin n) := d i * (c i : K)⁻¹
  have hM : diagonal d * (scale c * iso v U).inv = (iso v W).inv * diagonal f := by
    change diagonal d * ((iso v U).inv * diagonal (fun i => (↑(c i)⁻¹ : K))) = _
    rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,diagonal_mul_diagonal]
    simp [f]
  have hpres : Presents v ((iso v W).inv * diagonal f) f := by
    refine ⟨W.inv,1,⟨W.val,W.val_inv⟩,⟨1,one_mul _⟩,?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
    rfl
  rw [hM,logCost,power_presented v _ _ _ hpres,tilt]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  have hpos : 0 < (v (c i : K) : ℝ) := NNReal.coe_pos.mpr (v.pos_iff.mpr (c i).ne_zero)
  rw [show f i = _ from rfl, map_mul, map_inv₀, NNReal.coe_mul, NNReal.coe_inv,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_def_of_pos (inv_pos.mpr hpos),
    Real.log_inv,hc]
  ring_nf

#print axioms lift_adapted
#print axioms tilt_derivative
#print axioms tilt_eq
end
end SmithGauge
