import GrowthCycle
import GrowthCommon
import GrowthPositive

/-! If powers of the cyclic product stabilize at trace one, choose a
metric making its stable part isometric and its complement small. -/

namespace GrowthGauge
open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι 𝕜

private def val (Y T : M) : ℝ := RCLike.re (Y⁻¹ᴴ * T * Y⁻¹).trace

private theorem val_add (Y S T : M) : val Y (S+T) = val Y S + val Y T := by
  simp only [val, Matrix.mul_add, Matrix.add_mul, trace_add, map_add]

private theorem val_sq (X A Y : M) :
    val Y (Aᴴ * (Xᴴ * X) * A) = ‖X * A * Y⁻¹‖^2 := by
  have he := congrArg RCLike.re (GrowthExact.square_trace (X*A*Y⁻¹))
  rw [trace_mul_comm, conjTranspose_mul, conjTranspose_mul, RCLike.ofReal_re] at he
  simpa only [val,Matrix.mul_assoc] using he

private theorem val_gram (X : M) (hx : IsUnit X.det) (P : M) :
    val X (Xᴴ * X * P) = RCLike.re P.trace := by
  rw [val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hx,
    conjTranspose_one, Matrix.one_mul, trace_mul_cycle, nonsing_inv_mul _ hx, Matrix.one_mul]

theorem Node.identify (v : Node ι 𝕜) (A G : M) (t : 𝕜) :
    (v.input + (t • (A*v.q))ᴴ * G * (t • (A*v.q))) * v.p = v.kᴴ * v.k := by
  rw [Matrix.add_mul, v.input_p, Matrix.mul_assoc _ _ v.p, Matrix.smul_mul,
    Matrix.mul_assoc A, v.qp, Matrix.mul_zero, smul_zero, Matrix.mul_zero, add_zero]

theorem Node.Edge.bound {u v : Node ι 𝕜} {A X Y G H : M} (e : u.Edge v A)
    (hg : G.PosDef) (ex : G = Xᴴ * X) (ey : H = Yᴴ * Y) (hy : IsUnit Y.det)
    (h : G * u.p = u.kᴴ * u.k) (t : ℝ)
    (hH : H = v.input + ((t : 𝕜) • (A*v.q))ᴴ * G * ((t : 𝕜) • (A*v.q))) :
    t^2 * (‖X*A*Y⁻¹‖^2 - 1) ≤ Fintype.card ι := by
  have hP : H * v.p = v.kᴴ * v.k := by rw [hH]; exact v.identify _ _ _
  have h1 : val Y (v.kᴴ * v.k) = 1 := by
    rw [← hP,ey,val_gram _ hy, v.trace_p, RCLike.one_re]
  have h2 : val Y H = Fintype.card ι := by
    have hc := val_gram Y hy (1 : M)
    rwa [Matrix.mul_one, ← ey, trace_one, RCLike.natCast_re] at hc
  have h3 : 0 ≤ val Y v.input :=
    (RCLike.nonneg_iff.mp
      (v.input_pd.posSemidef.conjTranspose_mul_mul_same Y⁻¹).trace_nonneg).1
  have h4 := congrArg (val Y) (e.transport hg.isHermitian h)
  rw [val_add, h1, ex, val_sq, val_sq] at h4
  rw [hH, val_add, ex, val_sq, Matrix.mul_smul, Matrix.smul_mul, norm_smul,
    RCLike.norm_ofReal, mul_pow, sq_abs] at h2
  rw [h4, add_sub_cancel_left]
  linarith only [h2,h3]

theorem near_unit {A B C : M} (ht : (A*(B*C)).trace = 1)
    (hs : ∃ k : ℕ, (A*(B*C))^(k+1) = (A*(B*C))^k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Wires ι 𝕜, cost w A B C ≤ (1+ε)^3 := by
  obtain ⟨u,v,w,a,b,c,hn⟩ := cycle ht hs
  let n := (Fintype.card ι : ℝ)
  let t := Real.sqrt (n/ε+1)
  have ht2 : t^2 = n/ε+1 := Real.sq_sqrt (by unfold n; positivity)
  have aux (r : ℝ) (hr : 0 ≤ r) (he : t^2 * (r^2 - 1) ≤ n) : r ≤ 1 + ε := by
    have hh : 0 < t^2 := ht2.symm ▸ (by unfold n; positivity)
    have hx : n ≤ t^2 * ε := by rw [ht2, add_mul, div_mul_cancel₀ _ hε.ne', one_mul]; linarith
    have hy := (mul_le_mul_iff_right₀ hh).mp (he.trans hx)
    nlinarith
  obtain ⟨G,H,J,hG,hH,hJ,eG,eH,eJ⟩ :=
    forms (Node.nil_cycle b c hn (t : 𝕜)) u.input_pd v.input_pd w.input_pd
  obtain ⟨X,hx,ex⟩ := gram hG
  obtain ⟨Y,hy,ey⟩ := gram hH
  obtain ⟨Z,hz,ez⟩ := gram hJ
  have x : G * u.p = u.kᴴ * u.k := by rw [eG]; exact u.identify _ _ _
  have y : H * v.p = v.kᴴ * v.k := by rw [eH]; exact v.identify _ _ _
  have z : J * w.p = w.kᴴ * w.k := by rw [eJ]; exact w.identify _ _ _
  refine ⟨⟨X,Y,Z,hx,hy,hz⟩, ?_⟩
  have s1 := aux _ (norm_nonneg _) (a.bound hG ex ey hy x t eH)
  have s2 := aux _ (norm_nonneg _) (b.bound hH ey ez hz y t eJ)
  have s3 := aux _ (norm_nonneg _) (c.bound hJ ez ex hx z t eG)
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul s1 s2 (norm_nonneg _) (by positivity)) s3
    (norm_nonneg _) (by positivity)

open GrowthPositive

theorem near {A B C : M} {h : ℝ} (hh : 0 < h) (hd : Settles (h : 𝕜) (A * (B * C)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Wires ι 𝕜, cost w A B C ≤ h*(1+ε)^3 := by
  let a := (h : 𝕜)⁻¹ • A
  have hc : (h : 𝕜) ≠ 0 := by exact_mod_cast hh.ne'
  have ht : (a*(B*C)).trace = 1 := by
    unfold a
    rw [Matrix.smul_mul, trace_smul, hd.1, smul_eq_mul, inv_mul_cancel₀ hc]
  obtain ⟨k,hk⟩ := hd.2
  have hs : (a*(B*C))^(k+1) = (a*(B*C))^k := by
    unfold a
    rw [Matrix.smul_mul, smul_pow, smul_pow, hk, smul_smul, pow_succ, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]
  obtain ⟨w, hw⟩ := near_unit ht ⟨k,hs⟩ hε
  refine ⟨w,le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw hh.le)⟩
  rw [cost,cost,show a = (h : 𝕜)⁻¹ • A from rfl, Matrix.mul_smul, Matrix.smul_mul,
    norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hh, ← mul_assoc h, ← mul_assoc h,
    ← mul_assoc h, mul_inv_cancel₀ hh.ne', one_mul]

#print axioms near_unit
#print axioms near
end
end GrowthGauge
