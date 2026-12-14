import GrowthDualMap
import GrowthDualSigns

/-! A coordinate bound from a cheap approximate dependence among columns.
Only the Gram form and a bounded correction to the response are used. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual GrowthFrame
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {τ : Type*} [Fintype τ] [DecidableEq τ]
  {G : Matrix τ τ ℝ} (hz : G.PosSemidef)

theorem low_comm (s : ℝ) : G * low hz s = low hz s * G := by
  have hh := low_intertwine hz hz G 1 s zero_lt_one (by rw [one_smul])
  rw [one_mul] at hh
  exact hh.symm

theorem high_ineq (s : ℝ) (x : Matrix τ Unit ℝ) :
    s * ‖high hz s * x‖^2 ≤ (xᴴ * (G*x)).trace := by
  have hg : (G - s • high hz s).PosSemidef := by
    have hu := (excess_psd hz s).add (hz.mul_mul_conjTranspose_same (low hz s))
    rw [low_adj,Matrix.mul_assoc,low_comm,← Matrix.mul_assoc,low_idem,
      excess_eq,low,Matrix.sub_mul,Matrix.one_mul] at hu
    simp only [RCLike.ofReal_real_eq_id,id_eq] at hu
    convert hu using 1
    abel
  have h := (hg.conjTranspose_mul_mul_same x).trace_nonneg
  have he : xᴴ*(high hz s*x) = (high hz s*x)ᴴ*(high hz s*x) := by
    rw [conjTranspose_mul,high_adj,Matrix.mul_assoc,
      ← Matrix.mul_assoc (high hz s),high_idem]
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.mul_smul,he,trace_sub,trace_smul,smul_eq_mul,sub_nonneg] at h
  rw [← trace_energy]
  exact h

theorem low_ineq (s : ℝ) (hs : 0 ≤ s) (x : Matrix τ Unit ℝ) :
    (xᴴ * (low hz s * (G*x))).trace ≤ s * ‖x‖^2 := by
  have h := ((low_cap_one hz s hs).conjTranspose_mul_mul_same x).trace_nonneg
  rw [Matrix.mul_assoc (low hz s) G,low_comm,← Matrix.mul_assoc (low hz s),low_idem,Matrix.mul_assoc,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
    trace_smul,smul_eq_mul,Matrix.mul_assoc (low hz s),sub_nonneg] at h
  rw [← trace_energy]
  exact h

theorem near_kernel (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hbig : 1024 ≤ r*s)
    (hsmall : s ≤ 1/8) (e w : Matrix τ Unit ℝ)
    (hw : ‖w‖^2 ≤ 2/r)
    (hk : ((e+w)ᴴ * (G*(e+w))).trace ≤ 1/r) :
    ‖high hz s * e‖ ≤ 1/16 := by
  have hr' : 8192 ≤ r := by linarith only [hbig,mul_le_mul_of_nonneg_left hsmall hr.le]
  have hu : ‖high hz s * w‖ ≤ 1/32 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/32)).mp
    refine (proj_contract _ (high_adj hz s) (high_idem hz s) w).trans (hw.trans ?_)
    rw [div_le_iff₀ hr]
    linarith only [hr']
  have hv : ‖high hz s * (e+w)‖ ≤ 1/32 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/32)).mp
    apply le_of_mul_le_mul_left _ hs
    refine (high_ineq hz s _).trans (hk.trans ?_)
    rw [div_le_iff₀ hr]
    linarith only [hbig]
  have ht := norm_sub_le (high hz s * (e+w)) (high hz s * w)
  rw [Matrix.mul_add,add_sub_cancel_right] at ht
  rw [Matrix.mul_add] at hv
  linarith only [hu,hv,ht]

omit [DecidableEq τ] in
theorem inner_le (x y : Matrix τ Unit ℝ) : (xᴴ*y).trace ≤ ‖x‖*‖y‖ := by
  have h : ‖xᴴ*y‖ = |(xᴴ*y).trace| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    simp [GrowthAlignment.rowSquare,Matrix.trace]
  have he := Matrix.frobenius_norm_mul xᴴ y
  rw [h,Matrix.frobenius_norm_conjTranspose] at he
  exact le_trans (le_abs_self _) he

theorem bound (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hbig : 1024 ≤ r*s)
    (hsmall : s ≤ 1/8) (j : τ) (w u b : Matrix τ Unit ℝ)
    (hw : ‖w‖^2 ≤ 2/r)
    (hk : ((basisLabel j+w)ᴴ * (G*(basisLabel j+w))).trace ≤ 1/r)
    (hu : ‖u‖^2 ≤ 5) (hj : u j () = 1)
    (hb : b = u - (2:ℝ) • (G*basisLabel j)) :
    1/2 ≤ (low hz s*b) j () := by
  let e : Matrix τ Unit ℝ := basisLabel j
  have he (v : Matrix τ Unit ℝ) : (eᴴ * v).trace = v j () := by
    simp [e,basisLabel,Matrix.mul_apply,Matrix.trace,ite_mul]
  have he' : ‖e‖^2 = 1 := by rw [← trace_energy,he]; simp [e,basisLabel]
  have hh := near_kernel hz r s hr hs hbig hsmall e w hw hk
  have hc : ((high hz s * e)ᴴ*u).trace ≤ 3/16 := by
    refine (inner_le _ _).trans ?_
    have h : ‖u‖ ≤ 3 := by nlinarith only [hu]
    exact (mul_le_mul hh h (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hl := low_ineq hz s hs.le e
  rw [he',mul_one] at hl
  have ha : (eᴴ*(low hz s*u)).trace = 1 - ((high hz s*e)ᴴ*u).trace := by
    rw [low,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,trace_sub,conjTranspose_mul,
      high_adj,Matrix.mul_assoc,he,hj]
  rw [← he (low hz s*b),hb,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul,ha]
  change 1 - _ - 2 * (eᴴ*(low hz s*(G*e))).trace ≥ 1/2
  linarith only [hc,hl,hsmall]

#print axioms bound
end
end GrowthHeavy
