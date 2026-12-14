import GrowthMomentFrame

namespace GrowthRepair
open Matrix Finset GrowthExact GrowthDual
open GrowthSpectral
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

variable {I : Type} [Fintype I] [DecidableEq τ]

/-- On the large Gram space, the discarded trace is at most the squared
response norm divided by the cutoff. The columns may have any lengths. -/
theorem removed (X : Matrix I τ 𝕜) (w : Matrix τ Unit 𝕜) (T : Matrix I Unit 𝕜)
    (ht : X*w = T) (s : ℝ) (hs : 0 < s) :
    s * (‖T‖^2 - RCLike.re (wᴴ*(small X s * (Xᴴ*T))).trace) ≤ ‖Xᴴ*T‖^2 := by
  let G := Xᴴ*X
  have hz : G.PosSemidef := posSemidef_conjTranspose_mul_self X
  let P := high hz s
  let b := Xᴴ*T
  have hb : G*w = b := by unfold G b; rw [Matrix.mul_assoc,ht]
  have hw : wᴴ * (P*w) = (P*w)ᴴ * (P*w) := by
    rw [conjTranspose_mul,show Pᴴ=P from high_adj hz s,Matrix.mul_assoc,
      ← Matrix.mul_assoc P P,show P*P=P from high_idem hz s]
  have he : s * ‖P*w‖^2 ≤ RCLike.re (wᴴ*(P*b)).trace := by
    have hu := (RCLike.nonneg_iff.mp
      ((excess_psd hz s).conjTranspose_mul_mul_same w).trace_nonneg).1
    rw [excess_eq,Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,
      hb,Matrix.mul_sub,Matrix.mul_smul,hw,trace_sub,map_sub,trace_smul,smul_eq_mul,
      RCLike.re_ofReal_mul,trace_energy,sub_nonneg] at hu
    exact hu
  have h0 := sq_nonneg ‖(s:𝕜) • (P*w) - b‖
  rw [GrowthFrame.rect_diff,norm_smul,RCLike.norm_ofReal,abs_of_pos hs,Matrix.smul_mul,
    trace_smul,smul_eq_mul,RCLike.re_ofReal_mul,trace_mul_comm,
    ← RCLike.conj_re,← RCLike.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    show Pᴴ=P from high_adj hz s,Matrix.mul_assoc] at h0
  have ht' : RCLike.re (wᴴ*b).trace = ‖T‖^2 := by
    unfold b
    rw [← Matrix.mul_assoc,← conjTranspose_mul,ht,trace_energy]
  change s*(‖T‖^2 - RCLike.re (wᴴ*((1-P)*b)).trace) ≤ ‖b‖^2
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,trace_sub,map_sub,ht',sub_sub_cancel]
  linarith only [h0,mul_le_mul_of_nonneg_left he hs.le]

variable (A B C : τ → Matrix ι ι 𝕜) {b ε : ℝ}

def raw : Matrix (Coord ι) τ 𝕜 :=
  Matrix.of fun z t => term (A t) (B t) (C t) z.1 z.2

omit [DecidableEq τ] [Fintype ι] in
theorem raw_exact (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    raw A B C * coeff 𝕜 (fun _ => 1) = target ι 𝕜 := by
  ext ⟨i,j⟩ u
  simpa [raw,coeff,target,Matrix.mul_apply,Matrix.sum_apply] using
    congrArg (fun M => M i j) hid

omit [DecidableEq τ] [Fintype τ] in
theorem raw_apply (t : τ) :
    ((raw A B C)ᴴ * target ι 𝕜) t () =
      (weights A B C t : 𝕜) * response A B C t () := by
  rw [response_apply,weights]
  have h := atom_scale (A t) (B t) (C t)
  rw [Matrix.mul_apply]
  change (∑ z : (ι × ι × ι) × (ι × ι × ι), _) = _
  rw [Fintype.sum_prod_type]
  simp [raw,target,Matrix.one_apply,mul_ite]
  have e := congrArg (fun M => star (Matrix.trace M)) h
  simp only [trace_smul,smul_eq_mul,star_mul,RCLike.star_def,RCLike.conj_ofReal] at e
  simpa [Matrix.trace,mul_comm,RCLike.star_def] using e.symm

omit [DecidableEq τ] in
theorem response_energy :
    ‖(raw A B C)ᴴ * target ι 𝕜‖^2 ≤ ∑ t, weights A B C t ^2 := by
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique]
  refine sum_le_sum fun t _ => ?_
  change ‖((raw A B C)ᴴ * target ι 𝕜) t ()‖^2 ≤ _
  rw [raw_apply,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (weights_nonneg A B C _)]
  have h := mul_le_mul_of_nonneg_left (response_le A B C t) (weights_nonneg A B C t)
  rw [mul_one] at h
  exact pow_le_pow_left₀ (mul_nonneg (weights_nonneg A B C t) (norm_nonneg _)) h 2

def score (s : ℝ) (t : τ) :=
  (small (raw A B C) s * ((raw A B C)ᴴ * target ι 𝕜)) t ()

theorem score_energy (s : ℝ) :
    ∑ t, ‖score A B C s t‖^2 ≤ ∑ t, weights A B C t ^2 := by
  have hh := GrowthFrame.proj_contract (small (raw A B C) s) (low_adj _ _)
    (low_idem _ _) ((raw A B C)ᴴ * target ι 𝕜)
  have he := hh.trans (response_energy A B C)
  simpa only [GrowthAlignment.rowSquare,Fintype.sum_unique,score] using he

theorem score_total (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (s : ℝ) (hs : 0 < s) :
    s * (n^3 - ∑ t, RCLike.re (score A B C s t)) ≤ ∑ t, weights A B C t ^2 := by
  have hu := (removed _ _ _ (raw_exact A B C hid) s hs).trans (response_energy A B C)
  rw [target_norm] at hu
  have he (z : Matrix τ Unit 𝕜) :
      RCLike.re ((coeff 𝕜 (fun _ => 1))ᴴ * z).trace = ∑ t, RCLike.re (z t ()) := by
    simp [Matrix.trace,Matrix.mul_apply,coeff]
  rw [he] at hu
  exact hu

/-- A set of exceptional labels can be arbitrary, including terms of full
matrix rank. Only the complement is required to pass the signed test. -/
theorem raw_penalty (h : Efficient b ε A B C) (s L : ℝ) (hs : 0 < s) (hl : 0 < L)
    (J : Finset τ) (hcut : 2*energyCap A B C b ε ≤ s*n^3)
    (hsize : J.card*energyCap A B C b ε ≤ (n^3/4)^2)
    (hgood : ∀ t ∉ J, RCLike.re (score A B C s t) ≤ weights A B C t / L) :
    n^3 * L ≤ 4 * ∑ t, weights A B C t := by
  let f (t : τ) := ‖score A B C s t‖
  have he : ∑ t ∈ J, f t ^ 2 ≤ energyCap A B C b ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _))
      ((score_energy A B C s).trans (weight_energy A B C h))
  have hj : (∑ t ∈ J, f t) ≤ n^3/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hc : (∑ t ∈ J, f t)^2 ≤ J.card * ∑ t ∈ J, f t^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) f
    exact hc.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans hsize)
  have hg : (∑ t, RCLike.re (score A B C s t)) ≤
      (∑ t, weights A B C t) / L + n^3/4 := by
    rw [sum_div]
    have hsum : ∑ t, (if t ∈ J then f t else 0) = ∑ t ∈ J, f t := by
      simp
    refine le_trans ?_ (add_le_add (le_refl _) (hsum.le.trans hj))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    split
    · exact (RCLike.re_le_norm _).trans (le_add_of_nonneg_left
        (div_nonneg (weights_nonneg A B C t) hl.le))
    · next ht => simpa using hgood t ht
  have ht := (score_total A B C h.1 s hs).trans (weight_energy A B C h)
  have hmass : n^3/2 ≤ ∑ t, RCLike.re (score A B C s t) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [ht,hcut]
  have hw : n^3/4 ≤ (∑ t, weights A B C t)/L := by linarith only [hg,hmass]
  linarith only [(le_div_iff₀ hl).mp hw]

end
end GrowthRepair
