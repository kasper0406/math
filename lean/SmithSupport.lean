import SmithScaleLimit

/-! A purely support-based certificate in arbitrary matched coordinates.
The pairing is identity, with any diagonal factors absorbed at one end. -/
namespace SmithGauge
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithReductionSort
open scoped NNReal
noncomputable section

open SmithReductionSpectrum
variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

abbrev Scores (r : E → ℕ) := (h : Half E) → Fin (r h.1) → ℝ

variable (w : E → ℝ) (z : Scores r) (m : V → ℝ)

def Covered : Prop :=
  ∀ i j, T i j ≠ 0 → m i ≤ ∑ h : Ends owner i, z h.val (j.2 h)

def partitionFee (w : ℝ) {n : ℕ} (a b : Fin n → ℝ) :=
  w * Real.log (∑ j, Real.exp ((a j+b j)/w))

def dualCost (w : E → ℝ) (z : Scores r) (m : V → ℝ) :=
  (∑ e, partitionFee (w e) (z (e,false)) (z (e,true))) - ∑ i, m i

theorem partition_scale {n : ℕ} (a b : Fin n → ℝ) (w l : ℝ) (hw : 0 < w) (hl : 0 < l)
    (u c : Fin n → Kˣ) (hu : ∀ j, Real.log (v (coeff u j)) = -(a j)/l)
    (hc : ∀ j, Real.log (v (coeff c j)) = -(b j)/l) :
    l*logCost v (l/w) (pair 1 (scale u) (scale c)) = partitionFee w a b := by
  rw [pair_scale,Matrix.mul_one,diagonal_mul_diagonal,logCost,
    power_presented v _ _ _ (SmithIdeal.diagonal_presents v _)]
  have he (j) : (v (coeff u⁻¹ j * coeff c⁻¹ j) : ℝ)^(l/w) =
      Real.exp ((a j+b j)/w) := by
    have hu' := NNReal.coe_pos.mpr (v.pos_iff.mpr (u j).ne_zero)
    have hc' := NNReal.coe_pos.mpr (v.pos_iff.mpr (c j).ne_zero)
    simp only [coeff,Pi.inv_apply,Units.val_inv_eq_inv_val,map_mul,map_inv₀,
      NNReal.coe_mul,NNReal.coe_inv]
    rw [Real.rpow_def_of_pos (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_inv,Real.log_inv]
    unfold coeff at hu hc
    rw [hu,hc]
    congr 1
    field_simp
  simp only [he,partitionFee]
  field_simp

omit [Fintype V] in
theorem Covered.vertex (hc : Covered owner r T z m) (i : V) (hs : ∃ j, T i j ≠ 0)
    (l : ℝ) (hl : 0 < l) (u : Sizes K r)
    (hu : ∀ h j, Real.log (v (coeff (u h) j)) = -(z h j)/l) :
    l*SmithGauge.vertex v (move owner r T (fun h => scale (u h)) i) ≤
      l*SmithGauge.vertex v (T i) - m i := by
  unfold move
  rw [vertex_scale,← le_div_iff₀' hl]
  obtain ⟨j,hj⟩ := hs
  unfold site logMax
  refine csSup_le ⟨_,j,(),v.pos_iff.mpr hj,rfl⟩ ?_
  rintro _ ⟨y,_,hy,rfl⟩
  have he : Real.log (v (T i y)) ≤ SmithGauge.vertex v (T i) :=
    (Real.log_le_iff_le_exp (NNReal.coe_pos.mpr hy)).mpr (vertex_entry v _ y)
  have hc' := hc i y (v.pos_iff.mp hy)
  simp only [one_mul,motion,hu,div_eq_mul_inv,← sum_mul,sum_neg_distrib]
  rw [← div_eq_mul_inv]
  field_simp
  nlinarith

theorem Covered.bound (hc : Covered owner r T z m) (hv : AllLengths v)
    (hw : ∀ e, 0 < w e) (hT : ∀ i, ∃ j, T i j ≠ 0) (l : ℝ) (hl : 0 < l) :
    ∃ G, l*cost v owner r (fun e => l/w e) T 1 G ≤
      dualCost r w z m + l*(∑ i, SmithGauge.vertex v (T i)) := by
  choose u hu using fun h j => hv (-(z h j)/l)
  let G : Moves K r := fun h => scale (u h)
  refine ⟨G,?_⟩
  have he (e) : l * logCost v (l / w e)
      (pair ((1 : Bonds K r) e) (G (e,false)) (G (e,true))) =
      partitionFee (w e) (z (e,false)) (z (e,true)) :=
    partition_scale v _ _ _ l (hw e) hl (u (e,false)) (u (e,true))
      (hu (e,false)) (hu (e,true))
  have hs := sum_le_sum (s:=univ) (fun i _ =>
    hc.vertex v owner r T z m i (hT i) l hl u hu)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hs
  have hsum := sum_congr (s₁:=univ) rfl (fun e _ => he e)
  rw [← mul_sum] at hsum
  rw [cost,mul_add,hsum,dualCost]
  unfold G
  linarith

open Ultra

theorem Covered.rate_bound (hc : Covered owner r T z m) (hv : DenseLengths v)
    (h : TreeIncidence owner) (hw : ∀ e, 0 < w e) (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (he : evaluate owner r T 1 = F)
    (l : ℝ) (hl : 0 < l) :
    rate v owner w F l ≤ dualCost r w z m + l*(∑ i, SmithGauge.vertex v (T i)) := by
  let S := mapTables (emb v) owner r T
  have hS : Covered owner r S z m := by
    intro x j hj
    exact hc x j (fun hx => hj (by simp [S,mapTables,hx]))
  have hf : evaluate owner r S 1 = fun x => emb v (F x) := by
    have hu : mapBonds (emb v) r (1 : Bonds K r) = 1 := by
      funext e
      simp only [mapBonds,Pi.one_apply]
      ext i j : 1
      simp [Matrix.one_apply]
    rw [← hu]
    funext x
    rw [← he]
    exact map_evaluate owner r T 1 (emb v) x
  have ht (x) : ∃ j, S x j ≠ 0 := by
    apply (nonzero_data owner r S 1 i _).1 x
    rw [hf]
    exact (map_ne_zero_iff (emb v) (emb v).injective).mpr hi
  obtain ⟨G,hG⟩ := hS.bound (norm v) owner r S w z m (all_lengths v hv) hw ht l hl
  have hu := h.attain v owner (fun e => l/w e) F (fun e => div_pos hl (hw e)) i hi
  have hvx (x) : SmithGauge.vertex (norm v) (S x) = SmithGauge.vertex v (T x) :=
    map_vertex v (norm v) (emb v) (isometry v) _
  simp only [hvx] at hG
  refine le_trans (mul_le_mul_of_nonneg_left (hu.2 ?_) hl.le) hG
  refine ⟨r,move owner r S G,moveBonds r 1 G,?_,?_⟩
  · rw [← hf]
    exact funext (evaluate_gauge owner r S 1 G)
  · rw [cost_mul,one_mul]

end
end SmithGauge
