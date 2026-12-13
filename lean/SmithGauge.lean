import SmithEndpoints

/-! Half-edge gauges over the valued field. The forward change acts on
vertex vectors and the inverse change acts on the pairing. -/
namespace SmithGauge
open Matrix SmithReductionSpectrum SmithVariation SmithEdge SmithEndpoints
open scoped NNReal
noncomputable section

abbrev Gauge (R : Type*) [CommRing R] (n : ℕ) := (Matrix (Fin n) (Fin n) R)ˣ

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

/-- An integral change with integral inverse acts in the ambient field. -/
def iso : Gauge v.valuationSubring n →* Gauge K n :=
  Units.map v.valuationSubring.subtype.mapMatrix.toMonoidHom

def scale (a : Fin n → Kˣ) : Gauge K n where
  val := diagonal (fun i => (a i : K))
  inv := diagonal (fun i => (↑(a i)⁻¹ : K))
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

/-- Two orthonormal bases and one list of relative lengths suffice for
any invertible change. No value-group or field extension is needed. -/
theorem factor (G : Gauge K n) :
    ∃ (U V : Gauge v.valuationSubring n) (a : Fin n → Kˣ),
      G = iso v U * scale a * iso v V := by
  obtain ⟨d,A,B,hd,_,⟨L,hL⟩,⟨R,hR⟩,hM⟩ :=
    SmithReductionSort.exists_sorted v G.val (det_ne_zero_of_left_inverse G.inv_val)
  refine ⟨⟨A,L,mul_eq_one_comm.mp hL,hL⟩,⟨B,R,hR,mul_eq_one_comm.mp hR⟩,
    fun i => Units.mk0 _ (hd i),Units.ext ?_⟩
  exact hM

/-- A pairing in the new endpoint coordinates. -/
def pair (M : Matrix (Fin n) (Fin n) K) (G H : Gauge K n) :=
  G.invᵀ * M * H.inv

theorem pair_det {M : Matrix (Fin n) (Fin n) K} (hm : M.det ≠ 0) (G H : Gauge K n) :
    (pair M G H).det ≠ 0 := by
  rw [pair, det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero (det_ne_zero_of_left_inverse G.val_inv) hm)
    (det_ne_zero_of_left_inverse H.val_inv)

theorem pair_mul (M : Matrix (Fin n) (Fin n) K) (G H G' H' : Gauge K n) :
    pair M (G * G') (H * H') = pair (pair M G' H') G H := by
  change (G'.inv * G.inv)ᵀ * M * (H'.inv * H.inv) =
    G.invᵀ * (G'.invᵀ * M * H'.inv) * H.inv
  simp only [transpose_mul, Matrix.mul_assoc]

def coeff (a : Fin n → Kˣ) (i : Fin n) : K := (a i : K)

theorem pair_scale (M : Matrix (Fin n) (Fin n) K) (a b : Fin n → Kˣ) :
    pair M (scale a) (scale b) = diagonal (coeff a⁻¹) * M * diagonal (coeff b⁻¹) := by
  change (diagonal (coeff a⁻¹))ᵀ * M * diagonal (coeff b⁻¹) = _
  rw [diagonal_transpose]

theorem power_iso (p : ℝ) (M : Matrix (Fin n) (Fin n) K)
    (U V : Gauge v.valuationSubring n) :
    power v p (pair M (iso v U) (iso v V)) = power v p M := by
  obtain ⟨d,A,B,⟨L,hL⟩,⟨R,hR⟩,hM⟩ := exists_presentation v M
  rw [power_eq v p M d A B ⟨L,hL⟩ ⟨R,hR⟩ hM]
  refine power_eq v p _ d (U.invᵀ * A) (B * V.inv)
    ⟨L * U.valᵀ,?_⟩ ⟨V.val * R,?_⟩ ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᵀ, ← transpose_mul, U.inv_val,
      transpose_one, Matrix.one_mul,hL]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.inv, V.inv_val, Matrix.one_mul,hR]
  · change (U.inv.map v.valuationSubring.subtype)ᵀ * M * V.inv.map v.valuationSubring.subtype = _
    rw [hM,Matrix.map_mul,Matrix.map_mul,transpose_map]
    simp only [Matrix.mul_assoc]

def dir (a : Fin n → Kˣ) := delta v (coeff a⁻¹)

def logCost (p : ℝ) (M : Matrix (Fin n) (Fin n) K) :=
  Real.log (power v p M) / p

/-- At time zero, both charts describe the original power sum. -/
theorem start {M : Matrix (Fin n) (Fin n) K} (hm : M.det ≠ 0) (p : ℝ)
    (U V : Gauge v.valuationSubring n) (a b : Fin n → Kˣ) :
    edge n p (path v (pair M (iso v U) (iso v V)) (dir v a) (dir v b)) 0 =
      logCost v p M := by
  rw [initial v _ (pair_det hm _ _), power_iso]
  rfl

/-- At time one the outer isometries disappear. The two independent
nonintegral diagonal changes are exactly the log-length interpolation. -/
theorem finish {M : Matrix (Fin n) (Fin n) K} (hm : M.det ≠ 0) (p : ℝ)
    (U V U' V' : Gauge v.valuationSubring n) (a b : Fin n → Kˣ) :
    edge n p (path v (pair M (iso v U) (iso v V)) (dir v a) (dir v b)) 1 =
      logCost v p (pair M (iso v U' * scale a * iso v U) (iso v V' * scale b * iso v V)) := by
  rw [logCost, pair_mul, pair_mul, power_iso, pair_scale, dir, dir]
  exact finalValue v _ (pair_det hm _ _) p _ _ (fun i => (a⁻¹ i).ne_zero)
    (fun i => (b⁻¹ i).ne_zero)

#print axioms factor
#print axioms power_iso
#print axioms start
#print axioms finish
end
end SmithGauge
