import GrowthChordFrame
import GrowthFusionClip

/-! The three-factor Schatten inequality specialized to a scalar identity.
The proof uses only a unitary basis change and two scalar Cauchy estimates. -/
namespace GrowthSignal
open Matrix GrowthChord GrowthFrame GrowthLow GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 I U V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]

set_option maxHeartbeats 850000 in
theorem triple (X : Matrix I U 𝕜) (D : Matrix U V 𝕜) (Y : Matrix V I 𝕜) {c : ℝ}
    (hc : 0 < c) (hid : X * D * Y = (c:𝕜) • (1 : Matrix I I 𝕜)) :
    (Fintype.card I:ℝ)^3 * c^2 ≤ ‖X‖^2 * ‖D‖^2 * ‖Y‖^2 := by
  classical
  let L := basis Y
  let s i := Real.sqrt (eig Y i)
  have hs (i) : s i * s i = eig Y i := Real.mul_self_sqrt (eig_nn Y i)
  have hu : Lᴴ*L = 1 := (ps Y).isHermitian.eigenvectorUnitary.property.1
  let R := Y*L
  have he (i) : (∑ j, ‖R j i‖^2) = s i ^ 2 := by
    have hh := diag_row Rᴴ i
    rw [conjTranspose_conjTranspose] at hh
    simp only [R,L,GrowthChord.spectrum,diagonal_apply_eq,RCLike.ofReal_re,conjTranspose_apply,norm_star] at hh
    rw [sq,hs]
    exact hh.symm
  have hx : Lᴴ * X * D * R = (c:𝕜) • (1 : Matrix I I 𝕜) := by
    rw [show R = Y * L from rfl,← Matrix.mul_assoc,Matrix.mul_assoc Lᴴ X,Matrix.mul_assoc Lᴴ,
      hid,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]
  have hp (i) : 0 < s i := by
    by_contra! h
    have hz : s i = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have hh := he i
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hh
    have hv (j) : R j i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh j (mem_univ _)))
    have hw := congrArg (fun M => M i i) hx
    simp only [Matrix.mul_apply,hv,mul_zero,sum_const_zero,Matrix.smul_apply,one_apply_eq,
      smul_eq_mul,mul_one] at hw
    exact (RCLike.ofReal_ne_zero.mpr hc.ne') hw.symm
  let T : Matrix I I 𝕜 := diagonal fun i => ((s i:𝕜)⁻¹)
  let W := R*T
  have hi : Wᴴ*W = 1 := by
    rw [show W = R*T from rfl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ R]
    simp only [R,L,GrowthChord.spectrum,T,diagonal_conjTranspose,diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    simp only [Pi.star_apply,RCLike.star_def,map_inv₀,RCLike.conj_ofReal,← hs, RCLike.ofReal_mul]
    have hn := RCLike.ofReal_ne_zero (K:=𝕜) |>.mpr (hp i).ne'
    field_simp
  have hc' : Cap 1 Wᴴ := by
    unfold Cap
    rw [conjTranspose_conjTranspose,hi,RCLike.ofReal_one,one_smul,sub_self]
    exact PosSemidef.zero
  have hd : ‖D*W‖ ≤ ‖D‖ := by
    have ht := leftAction zero_le_one hc' Dᴴ
    rw [← conjTranspose_mul,frobenius_norm_conjTranspose,one_mul,frobenius_norm_conjTranspose] at ht
    exact le_of_sq_le_sq ht (norm_nonneg _)
  have hnorm : ‖Lᴴ * X‖ ≤ ‖X‖ :=
    le_of_sq_le_sq (change_basis Y X).le (norm_nonneg _)
  have hb : ∑ i, c * (s i)⁻¹ ≤ ‖X‖ * ‖D‖ := by
    have hh := rectBound (Lᴴ*X) (D*W)ᴴ
    rw [conjTranspose_conjTranspose,frobenius_norm_conjTranspose,← Matrix.mul_assoc,
      show W = R*T from rfl,← Matrix.mul_assoc,hx,Matrix.smul_mul,Matrix.one_mul] at hh
    rw [trace_smul,smul_eq_mul,RCLike.re_ofReal_mul] at hh
    have hr := hh.trans (mul_le_mul hnorm hd (norm_nonneg _) (norm_nonneg _))
    simpa only [T,trace,diag_apply,diagonal_apply_eq,map_sum,← RCLike.ofReal_inv,
      RCLike.ofReal_re,Finset.mul_sum] using hr
  have hy : ∑ i, (s i)^2 = ‖Y‖^2 := by
    have ht : ‖R‖^2 = ‖Y‖^2 := by
      have hh := congrArg RCLike.re (rect_trace R)
      rw [RCLike.ofReal_re] at hh
      unfold R L at hh
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basis Y),GrowthChord.unitary,
        Matrix.one_mul,rect_trace,RCLike.ofReal_re] at hh
      exact hh.symm
    rw [← ht,rowSquare,sum_comm]
    exact sum_congr rfl fun i _ => (he i).symm
  have ht := GrowthFusion.weighted s (fun i => c * (s i)⁻¹) (fun _ => c) (fun _ => c)
    (fun i => (hp i).le) (fun i => mul_nonneg hc.le (inv_nonneg.mpr (hp i).le))
    (fun _ => hc.le) (fun _ => le_rfl) (fun i => by rw [mul_assoc,inv_mul_cancel₀ (hp i).ne',mul_one])
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum univ (fun i => (s i)^2) c,hy] at ht
  have hw := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg hc.le (inv_nonneg.mpr (hp i).le)) hb 2)
    (by positivity))
  apply le_of_mul_le_mul_left _ hc
  convert hw using 1 <;> ring

#print axioms triple
end
end GrowthSignal
