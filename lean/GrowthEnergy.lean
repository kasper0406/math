import GrowthCyclic
import GrowthSplit
import Mathlib.Tactic.FieldSimp

/-! Explicit bounds on the two reweighted energies in the upper overlap. -/
namespace GrowthEnergy
open Matrix Finset GrowthTranspose GrowthHigh
open scoped ComplexOrder
noncomputable section

theorem combine {s a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h1 : Real.sqrt s * a ≤ C) (h2 : Real.sqrt s * b ≤ C) :
    Real.sqrt (s * (a*b)) ≤ C := by
  have hc : 0 ≤ C := (mul_nonneg (Real.sqrt_nonneg _) ha).trans h1
  apply Real.sqrt_le_iff.mpr
  refine ⟨hc, ?_⟩
  rw [sq C]
  have h := mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) hb) hc
  rwa [mul_mul_mul_comm, Real.mul_self_sqrt hs] at h

private theorem scale_trace (n D a : ℝ) (hn : 0 < n) (hd : 0 < D)
    (ht : a^2 ≤ 2*n^3*(8184*D)) :
    Real.sqrt (32768*D/n^3) * (24*n*a) ≤ 600000*(n*D) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (24*n), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 32768*D/n^3 * ((24*n)^2 * (2*n^3*(8184*D))) := by gcongr
    _ = (32768*24^2*2*8184) * (n*D)^2 := by field_simp
    _ ≤ _ := by
      rw [mul_pow 600000]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem scale_weight (n D b : ℝ) (hn : 0 < n) (hd : 0 < D)
    (hq : b^2 ≤ 8184*D * (16*n^2*(2*n^3) + 1700*(348160*D/n)^2*D)) :
    Real.sqrt (32768*D/n^3) * (2*b) ≤
      200000*(n*D) + 500000000000 * (Real.sqrt (D^5)/Real.sqrt (n^5)) := by
  let L := Real.sqrt (D^5)/Real.sqrt (n^5)
  have he : L^2 = D^5/n^5 := by
    unfold L
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow 2 b, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 32768*D/n^3 * (2^2 * (8184*D * (16*n^2*(2*n^3) + 1700*(348160*D/n)^2*D))) := by
      gcongr
    _ = (32768*4*8184*32) * (n*D)^2 + (32768*4*8184*1700*348160^2)*L^2 := by
      rw [he]
      field_simp
      ring
    _ ≤ (200000*(n*D))^2 + (500000000000*L)^2 := by
      rw [mul_pow 200000, mul_pow 500000000000]
      exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    _ ≤ (200000*(n*D) + 500000000000*L)^2 := by
      have hl : 0 ≤ L := by unfold L; positivity
      linarith only [show 0 ≤ n*D*L by positivity]

variable {I τ : Type*} [Fintype I] [Fintype τ]

theorem trace_bound (g r : τ → ℝ) (z : τ → I → ℂ) (hg : ∀ t, 0 ≤ g t)
    (hr : ∀ t, 0 ≤ r t) (hz : ∀ t, mass (z t) ≤ 1) :
    (covariance (fun t => g t * Real.sqrt (r t)) z).trace.re^2 ≤
      (∑ t, g t) * (∑ t, g t * r t) := by
  classical
  rw [← Matrix.one_mul (covariance _ z), trace_cov]
  simp only [quad, one_mulVec, GrowthWitness.self_dot, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  have h0 t : 0 ≤ g t * Real.sqrt (r t) := mul_nonneg (hg t) (Real.sqrt_nonneg _)
  have he : ∑ t, g t * Real.sqrt (r t) * mass (z t) ≤ ∑ t, g t * Real.sqrt (r t) :=
    sum_le_sum fun t _ => mul_le_of_le_one_right (h0 t) (hz t)
  apply (pow_le_pow_left₀ (sum_nonneg fun t _ =>
    mul_nonneg (h0 t) (GrowthWitness.mass_nonneg _)) he 2).trans
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun t => Real.sqrt (g t))
    (fun t => Real.sqrt (g t) * Real.sqrt (r t))
  have hs t := Real.sq_sqrt (hg t)
  have hm t := Real.mul_self_sqrt (hg t)
  have ht t := Real.sq_sqrt (hr t)
  simpa only [← mul_assoc, hm, mul_pow, hs, ht] using hc

open GrowthCyclic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem one_leg {g : τ → ℝ} {U V : Matrix ι ι ℂ} {u v : Rows ι τ}
    {n D : ℝ} {G : Mat ι} (h : Controlled g U V u v n D (348160*D/n) G)
    (J : Finset τ) (H : Mat ι) (r : τ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hΓ : ∑ t, g t ≤ 2*n^3) (hn : 0 < n) (hd : 0 < D) (hH : Hᴴ=H)
    (hz : ∀ t, mass (vectors U V u v t) ≤ 1)
    (hK : (((8*n:ℝ):ℂ) • (1:Mat ι) -
        (1-H)*covariance g (vectors U V u v)*(1-H)).PosSemidef)
    (hr : ∀ t, 0 ≤ r t) (hgr : ∑ t, g t * r t ≤ 8184*D) :
    Real.sqrt (32768*D/n^3) * energy J H g (fun t => Real.sqrt (r t)) (vectors U V u v) ≤
      800000*(n*D) + 500000000000 * (Real.sqrt (D^5)/Real.sqrt (n^5)) := by
  let z := vectors U V u v
  let c := fun t => Real.sqrt (r t)
  let W := covariance (fun t => g t * c t) z
  have ha : W.trace.re^2 ≤ 2*n^3*(8184*D) :=
    (trace_bound g r z hg hr hz).trans (mul_le_mul hΓ hgr
      (sum_nonneg fun t _ => mul_nonneg (hg t) (hr t)) (by positivity))
  have hw := h.weighted c
  have hsq t : c t ^ 2 = r t := Real.sq_sqrt (hr t)
  simp only [hsq] at hw
  have hb : ‖(G*W).trace‖^2 ≤ 8184*D * (16*n^2*(2*n^3) + 1700*(348160*D/n)^2*D) := by
    refine hw.trans ?_
    have hgn : 0 ≤ ∑ t, g t := sum_nonneg fun t _ => hg t
    gcongr
  have he := energy_bound J H G n g c z hH hg (fun _ => Real.sqrt_nonneg _) h.upper hK
  have he' : energy J H g c z ≤ 24*n*W.trace.re + 2*‖(G*W).trace‖ :=
    he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)) _)
  apply (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg (32768*D/n^3))).trans
  rw [mul_add]
  exact (add_le_add (scale_trace n D _ hn hd ha) (scale_weight n D _ hn hd hb)).trans
    (le_of_eq (by ring))

#print axioms combine
#print axioms trace_bound
#print axioms one_leg
end
end GrowthEnergy
