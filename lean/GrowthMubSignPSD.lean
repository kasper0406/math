import GrowthMubSign

/-! A coherence bound gives a common frame bound for any subset of the
vectors. Both matrix orientations are obtained by positive factorizations. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K L T : Type} [Fintype K] [Fintype L] [Fintype T]
local notation "M" => Matrix K K ℂ
local notation "V" => Matrix L L ℂ


open scoped ComplexOrder
variable [DecidableEq L]

theorem gram_bound (G : V) (u : ℝ) (hu : 0 ≤ u)
    (hg : ∀ i j, ‖G i j‖ ≤ (if i=j then 1 else 0) + u) (x : L → ℂ) :
    ‖star x ⬝ᵥ (G *ᵥ x)‖ ≤ (1 + (Fintype.card L:ℝ)*u) * ∑ i, ‖x i‖^2 := by
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  have hb (i j : L) :
      ‖star (x i) * (G i j * x j)‖ ≤
        (if i=j then ‖x i‖^2 else 0) + u * (‖x i‖ * ‖x j‖) := by
    rw [norm_mul,norm_mul,norm_star]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg i j) (norm_nonneg _))
      (norm_nonneg _)).trans_eq ?_
    split
    · subst j; ring
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (fun j _ => hb i j)))).trans ?_)
  simp only [sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_mul]
  have hq : (∑ i, ‖x i‖)^2 ≤ (Fintype.card L:ℝ) * ∑ i, ‖x i‖^2 := by
    have ha := sum_nonneg (s:=univ) (fun i _ =>
      sum_nonneg (s:=univ) fun j _ => sq_nonneg (‖x i‖ - ‖x j‖))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.sum_mul] at ha
    linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_left hq hu]

theorem gram_psd (G : V) (hG : G.PosSemidef) (u r : ℝ) (hu : 0 ≤ u)
    (hr : 1 + (Fintype.card L:ℝ)*u ≤ r)
    (hg : ∀ i j, ‖G i j‖ ≤ (if i=j then 1 else 0) + u) :
    ((r:ℂ) • (1:V) - G).PosSemidef := by
  have hr' : 0 ≤ (r:ℂ) := Complex.nonneg_iff.mpr ⟨show 0 ≤ r from le_trans (by positivity) hr,rfl⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.PosSemidef.one.smul hr').isHermitian.sub hG.isHermitian)
  intro x
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg]
  have he : star x ⬝ᵥ x = ((∑ i, ‖x i‖^2 : ℝ):ℂ) := by
    simp [dotProduct,RCLike.star_def,RCLike.conj_mul]
  rw [he,← Complex.ofReal_mul,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im]
  have hp := Complex.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg x)
  exact ⟨(Complex.re_le_norm _).trans ((gram_bound G u hu hg x).trans
    (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => sq_nonneg _))),hp.2.symm⟩


variable [DecidableEq K]

theorem dual_psd (W : Matrix K L ℂ) (r : ℝ) (hr : 0 < r)
    (hG : ((r:ℂ) • (1:V) - Wᴴ * W).PosSemidef) :
    ((r:ℂ) • (1:M) - W * Wᴴ).PosSemidef := by
  let D := (r:ℂ) • (1:M) - W * Wᴴ
  have hd : Dᴴ = D := by simp [D]
  have hw : W * ((r:ℂ) • (1:V) - Wᴴ * W) * Wᴴ = W * Wᴴ * D := by
    simp only [D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_assoc]
  have hh := (hG.mul_mul_conjTranspose_same W).add (posSemidef_self_mul_conjTranspose D)
  rw [hw,hd,← Matrix.add_mul,show W*Wᴴ + D = (r:ℂ) • (1:M) by unfold D; abel,
    Matrix.smul_mul,Matrix.one_mul] at hh
  have hi : 0 ≤ (r:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hr.le,rfl⟩
  have h := hh.smul hi
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')] at h
  exact h

theorem sign_psd {v : K × K → K → ℂ} (F : Frame v) (H : Finset (K × K))
    (u r : ℝ) (hu : 0 ≤ u) (hu' : 1/(Fintype.card K:ℝ) ≤ u^2) (hr : 1 + (H.card:ℝ)*u ≤ r) :
    ((r:ℂ) • (1:M) - ∑ i, proj (if i ∈ H then v i else 0)).PosSemidef := by
  let x : H → K → ℂ := fun i => v i.val
  have hsum : ∑ i, proj (if i ∈ H then v i else 0) = ∑ i, proj (x i) := by
    have hz : proj (0:K → ℂ) = 0 := by ext; simp [proj,leg]
    simp only [apply_ite proj,hz,← sum_filter]
    rw [show univ.filter (fun i => i ∈ H) = H by ext; simp]
    exact sum_subtype H (fun _ => Iff.rfl) (fun i => proj (v i))
  rw [hsum,← col_sum]
  refine dual_psd _ r (lt_of_lt_of_le (by positivity) hr) ?_
  refine gram_psd _ (posSemidef_conjTranspose_mul_self _) u r hu (by simpa using hr) ?_
  intro i j
  simp only [Matrix.mul_apply,conjTranspose_apply,columns,of_apply]
  by_cases hh : i=j
  · subst j
    rw [ite_eq_left rfl]
    have he : ∑ k, star (x i k) * x i k = (1:ℂ) := by
      rw [← Complex.ofReal_one,← F.unit i.val]
      simp [x,RCLike.star_def,RCLike.conj_mul]
    rw [he,norm_one]
    exact le_add_of_nonneg_right hu
  rw [ite_eq_right hh,zero_add]
  exact (sq_le_sq₀ (norm_nonneg _) hu).mp
    ((F.coherence _ _ (fun h => hh (Subtype.ext h))).trans hu')

#print axioms sign_psd
end
end GrowthMub
