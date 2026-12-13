import SmithGaugeSite

/-! Rescaling a chart at an intermediate time. Only equality of log
lengths is needed, never equality of choices of field elements. -/
namespace SmithGauge
open Finset SmithChart SmithVariation SmithEdge SmithEndpoints
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

def AllLengths := ∀ s : ℝ, ∃ a : Kˣ, Real.log (v (a : K)) = s

def Times (a c : Fin n → Kˣ) (t : ℝ) :=
  ∀ i, Real.log (v (coeff c i)) = t * Real.log (v (coeff a i))

theorem time_exists (h : AllLengths v) (a : Fin n → Kˣ) (t : ℝ) :
    ∃ c, Times v a c t := by
  choose c hc using fun i => h (t * Real.log (v (coeff a i)))
  exact ⟨c,hc⟩

theorem time_dir {a c : Fin n → Kˣ} {t : ℝ} (h : Times v a c t) (i : Fin n) :
    dir v c i = t * dir v a i := by
  unfold dir delta coeff
  specialize h i
  simp only [coeff] at h
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀, NNReal.coe_inv,
    Real.log_inv,h, mul_neg]

theorem path_time (M : Matrix (Fin n) (Fin n) K)
    {t : ℝ} (a b c d : Fin n → ℝ) (ha : ∀ i, c i = t * a i) (hb : ∀ i, d i = t * b i)
    (k : ℕ) : path v M a b k t = path v M c d k 1 := by
  unfold path
  split
  · rfl
  · simp only [logMax,one_mul,ha,hb,← mul_sum, mul_add]

theorem edge_time (M : Matrix (Fin n) (Fin n) K) (p : ℝ)
    {t : ℝ} (a b c d : Fin n → ℝ) (ha : ∀ i, c i = t * a i) (hb : ∀ i, d i = t * b i) :
    edge n p (path v M a b) t = edge n p (path v M c d) 1 := by
  simp only [edge,inc,path_time v M a b c d ha hb]

theorem left_time {M : Matrix (Fin n) (Fin n) K} (hm : M.det ≠ 0) (p : ℝ)
    (U V U' : Gauge v.valuationSubring n)
    {a c : Fin n → Kˣ} {t : ℝ} (ha : Times v a c t) :
    edge n p (path v (pair M (iso v U) (iso v V)) (dir v a) 0) t =
      logCost v p (pair M (iso v U' * scale c * iso v U) 1) := by
  have he : scale (1 : Fin n → Kˣ) = 1 := Units.ext (by exact Matrix.diagonal_one)
  have hz : ∀ i, dir v (1 : Fin n → Kˣ) i = t * (0 : Fin n → ℝ) i := by
    intro i
    simp [dir,delta,coeff]
  rw [edge_time v _ p _ _ _ _ (time_dir v ha) hz, finish v hm p U V U' V⁻¹, he,
    mul_one,map_inv,inv_mul_cancel]

theorem right_time {M : Matrix (Fin n) (Fin n) K} (hm : M.det ≠ 0) (p : ℝ)
    (U V V' : Gauge v.valuationSubring n)
    {b d : Fin n → Kˣ} {t : ℝ} (hb : Times v b d t) :
    edge n p (path v (pair M (iso v U) (iso v V)) 0 (dir v b)) t =
      logCost v p (pair M 1 (iso v V' * scale d * iso v V)) := by
  have he : scale (1 : Fin n → Kˣ) = 1 := Units.ext (by exact Matrix.diagonal_one)
  have hz : ∀ i, dir v (1 : Fin n → Kˣ) i = t * (0 : Fin n → ℝ) i := by
    intro i
    simp [dir,delta,coeff]
  rw [edge_time v _ p _ _ _ _ hz (time_dir v hb), finish v hm p U V U⁻¹ V', he,
    mul_one,map_inv,inv_mul_cancel]

theorem vertex_time {L P : Type*} [Fintype L] [DecidableEq L] [Fintype P]
    {r : L → ℕ} (U V : ∀ i, Gauge v.valuationSubring (r i)) (T : Slot P r → K)
    (ht : ∃ x, T x ≠ 0) {t : ℝ} {a c : ∀ i, Fin (r i) → Kˣ}
    (h : ∀ i, Times v (a i) (c i) t) :
    site v (act (fun i => iso v (U i)) T) (motion v a) t =
      vertex v (act (fun i => iso v (V i) * scale (c i) * iso v (U i)) T) := by
  rw [← vertex_finish v U V T ht c]
  have he (x : Slot P r) : motion v c x = t * motion v a x := by
    unfold motion
    rw [mul_sum]
    exact sum_congr rfl fun i _ => h i _
  simp only [site,logMax,he,one_mul]

#print axioms edge_time
#print axioms left_time
#print axioms right_time
#print axioms vertex_time
end
end SmithGauge
