import SmithPrepare

/-! Independent scalar renormalization at each half-edge preserves
the exact Smith cost. The vertex gains and bond losses cancel. -/
namespace SmithGauge.Ultra
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def rescale (c : Kˣ) (G : Gauge K n) : Gauge K n where
  val := (c : K) • G.val
  inv := (↑c⁻¹ : K) • G.inv
  val_inv := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.mul_inv,one_smul,G.val_inv]
  inv_val := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.inv_mul,one_smul,G.inv_val]

theorem rescale_val (c : Kˣ) (G : Gauge K n) (i j : Fin n) :
    (rescale c G).val i j = (c : K) * G.val i j := rfl

theorem rescale_inv (c : Kˣ) (G : Gauge K n) (i j : Fin n) :
    (rescale c G).inv i j = (↑c⁻¹ : K) * G.inv i j := rfl

variable (v : Valuation K ℝ≥0)

theorem power_smul (p : ℝ) (M : Matrix (Fin n) (Fin n) K) (c : K) :
    power v p (c • M) = (v c : ℝ)^p * power v p M := by
  obtain ⟨d,h⟩ := exists_presentation v M
  have hc : Presents v (c • M) (c • d) := by
    obtain ⟨A,B,hA,hB,he⟩ := h
    refine ⟨A,B,hA,hB,?_⟩
    rw [he,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [power_presented v p _ _ hc,power_presented v p M _ h,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,map_mul,NNReal.coe_mul,
    Real.mul_rpow (by positivity) (by positivity)]

theorem log_smul {p : ℝ} (hp : 0 < p) (M : Matrix (Fin n) (Fin n) K) (hm : M ≠ 0)
    (c : Kˣ) : logCost v p ((c : K) • M) = Real.log (v c.val) + logCost v p M := by
  have hc := NNReal.coe_pos.mpr (v.pos_iff.mpr c.ne_zero)
  rw [logCost,logCost,power_smul,Real.log_mul (Real.rpow_pos_of_pos hc _).ne'
    ((power_pos_iff _ _ hp _).mpr hm).ne',Real.log_rpow hc,add_div,
    mul_comm p,mul_div_cancel_right₀ _ hp.ne']

theorem pair_rescale {p : ℝ} (hp : 0 < p) (M : Matrix (Fin n) (Fin n) K) (hm : M ≠ 0)
    (c d : Kˣ) (G H : Gauge K n) :
    logCost v p (pair M (rescale c G) (rescale d H)) =
      -(Real.log (v c.val) + Real.log (v d.val)) + logCost v p (pair M G H) := by
  have hn : pair M G H ≠ 0 := by
    intro he
    have hh := pair_mul M G⁻¹ H⁻¹ G H
    rw [he,inv_mul_cancel,inv_mul_cancel] at hh
    exact hm (by simpa [pair] using hh)
  have he : pair M (rescale c G) (rescale d H) = (↑((c*d)⁻¹) : K) • pair M G H := by
    change ((↑c⁻¹ : K) • G.inv)ᵀ * M * ((↑d⁻¹ : K) • H.inv) = _
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_inv,Units.val_mul]
    rfl
  rw [he,log_smul v hp _ hn ((c*d)⁻¹),Units.val_inv_eq_inv_val,map_inv₀,NNReal.coe_inv,
    Real.log_inv,Units.val_mul,map_mul,NNReal.coe_mul,
    Real.log_mul (NNReal.coe_pos.mpr (v.pos_iff.mpr c.ne_zero)).ne'
      (NNReal.coe_pos.mpr (v.pos_iff.mpr d.ne_zero)).ne']

theorem vertex_rescale {L P : Type} [Fintype L] [DecidableEq L] [Fintype P]
    {s : L → ℕ} (T : Slot P s → K) (ht : ∃ i, T i ≠ 0) (c : L → Kˣ) (G : ∀ l, Gauge K (s l)) :
    vertex v (act (fun l => rescale (c l) (G l)) T) =
      (∑ l, Real.log (v (c l : K))) + vertex v (act G T) := by
  have he : act (fun l => rescale (c l) (G l)) T =
      act G (fun i => (∏ l, (c l : K)) * T i) := by
    funext x
    unfold act
    exact sum_congr rfl fun y _ => by
      simp only [rescale_val,prod_mul_distrib]
      ring
  rw [he,scalar_vertex v T ht _ (prod_ne_zero_iff.mpr (fun l _ => (c l).ne_zero)),
    map_prod,NNReal.coe_prod,Real.log_prod (fun l _ =>
      (NNReal.coe_pos.mpr (v.pos_iff.mpr (c l).ne_zero)).ne')]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def scaled {r : E → ℕ} (c : Half E → Kˣ) (G : Moves K r) : Moves K r :=
  fun h => rescale (c h) (G h)

theorem scaled_cost (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)
    (hp : ∀ e, 0 < p e) (ht : ∀ x, ∃ i, T x i ≠ 0) (hm : ∀ e, M e ≠ 0)
    (c : Half E → Kˣ) (G : Moves K r) :
    cost v owner r p T M (scaled c G) = cost v owner r p T M G := by
  have he := Fintype.sum_fiberwise owner (fun h => Real.log (v (c h : K)))
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool,sum_add_distrib] at he
  simp only [cost,scaled,move,fun x => vertex_rescale v (T x) (ht x)
    (fun h : Ends owner x => c h.val) (fun h => G h.val),
    fun e => pair_rescale v (hp e) (M e) (hm e) (c (e,false)) (c (e,true))
      (G (e,false)) (G (e,true)),sum_add_distrib,sum_neg_distrib]
  linarith only [he]

#print axioms rescale_val
#print axioms rescale_inv
#print axioms scaled_cost
end
end SmithGauge.Ultra
