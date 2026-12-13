import GrowthAlignment

/-! Coordinate the three rank-one projections from row averaging.
The middle estimate transfers a left support on the next factor to a
right support on the current factor by the cyclic trace defect. Taking
unit scalar phases on two consecutive factors leaves the third determined
by cyclic multiplication. All matrix norms are Frobenius norms. -/
namespace GrowthAligned
open Matrix GrowthAlignment
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem unitSquare (r : Matrix Unit ι 𝕜) (hr : ‖r‖ = 1) : r*rᴴ = 1 := by
  have ht := unitRowTrace r
  rw [hr, one_pow, RCLike.ofReal_one] at ht
  ext i j
  cases i
  cases j
  rw [Matrix.one_apply_eq]
  simpa only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] using ht

theorem outerNorm (r s : Matrix Unit ι 𝕜) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    ‖rᴴ*s‖ = 1 := by
  apply le_antisymm
  · simpa only [Matrix.frobenius_norm_conjTranspose, hr, hs, one_mul] using
      Matrix.frobenius_norm_mul rᴴ s
  · simpa only [← Matrix.mul_assoc r rᴴ s, unitSquare r hr, Matrix.one_mul, hr, hs,
      one_mul] using Matrix.frobenius_norm_mul r (rᴴ*s)

private theorem phase (U V : Matrix ι ι 𝕜) (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (z : 𝕜) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ ‖U - α • V‖ ≤ 2*‖U - z • V‖ := by
  by_cases hz : z = 0
  · refine ⟨1, norm_one, ?_⟩
    rw [hz, zero_smul, one_smul, sub_zero, hu]
    have hn := norm_sub_le U V
    rw [hu,hv] at hn
    linarith
  let α := (‖z‖ : 𝕜)⁻¹ * z
  have ha : ‖α‖ = 1 := by
    unfold α
    rw [norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : z-α = ((‖z‖-1 : ℝ) : 𝕜)*α := by
    have hh : (‖z‖:𝕜)*α = z := by
      unfold α
      rw [← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
        one_mul]
    rw [RCLike.ofReal_sub,RCLike.ofReal_one,sub_mul,one_mul,hh]
  refine ⟨α,ha,?_⟩
  have ht := norm_add_le (U-z • V) (z • V - α • V)
  rw [sub_add_sub_cancel, ← sub_smul, norm_smul,hv,mul_one,he,norm_mul,ha,mul_one,
    RCLike.norm_ofReal] at ht
  have hk := abs_norm_sub_norm_le (z • V) U
  rw [norm_smul,hv,mul_one,hu,norm_sub_rev] at hk
  linarith

private theorem neighbor (A B C : Matrix ι ι 𝕜) (r s : Matrix Unit ι 𝕜)
    (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    {ε : ℝ} (hd : ‖B - (C*A)ᴴ‖ ≤ ε) (hbr : ‖B - (rᴴ*r)*B‖ ≤ ε)
    (hcs : ‖C - (sᴴ*s)*C‖ ≤ ε) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ ‖B - α • (rᴴ*s)‖ ≤ 6*ε := by
  let P := sᴴ*s
  have hb' : ‖Bᴴ-C*A‖ ≤ ε := by
    rw [← Matrix.frobenius_norm_conjTranspose (Bᴴ-C*A),conjTranspose_sub,conjTranspose_conjTranspose]
    exact hd
  have hx : ‖(Bᴴ-C*A) - P*(Bᴴ-C*A)‖ ≤ ε := by
    refine le_trans (b := ‖Bᴴ-C*A‖) ?_ hb'
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [show P = sᴴ*s from rfl, residual _ _ hs]
    exact sub_le_self _ (sq_nonneg _)
  have hy : ‖(C - P*C)*A‖ ≤ ε := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rwa [ha,mul_one]
  have hp : ‖B - B*P‖ ≤ 2*ε := by
    have h := (norm_add_le _ _).trans (add_le_add hx hy)
    have he : (Bᴴ-C*A) - P*(Bᴴ-C*A) + (C - P*C)*A = Bᴴ-P*Bᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P C A]
      abel
    rw [he, ← two_mul] at h
    rw [← Matrix.frobenius_norm_conjTranspose (B-B*P),conjTranspose_sub,conjTranspose_mul,
        show Pᴴ=P from (rowProjection s hs).1]
    exact h
  have hq : ‖(B - (rᴴ*r)*B)*P‖ ≤ ε := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rwa [show ‖P‖ = 1 from outerNorm s s hs hs,mul_one]
  have h := (norm_add_le _ _).trans (add_le_add hp hq)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at h
  let z := (r*B*sᴴ) () ()
  have hz : (r*B*sᴴ) = z • (1 : Matrix Unit Unit 𝕜) := by
    ext i j
    cases i
    cases j
    simp [z]
  have he : (rᴴ*r)*B*P = z • (rᴴ*s) := by
    calc
      _ = rᴴ*(r*B*sᴴ)*s := by simp only [P, Matrix.mul_assoc]
      _ = _ := by rw [hz, Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [he] at h
  obtain ⟨α,hα,h'⟩ := phase B (rᴴ*s) hb (outerNorm r s hr hs) z
  exact ⟨α,hα, by linarith⟩

private theorem closeCycle (A B C : Matrix ι ι 𝕜) (u v w : Matrix Unit ι 𝕜)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hc : ‖C‖ = 1)
    {ε : ℝ} (hd : ‖A - (B*C)ᴴ‖ ≤ ε) (hb' : ‖B - vᴴ*w‖ ≤ 6*ε)
    (hc' : ‖C - wᴴ*u‖ ≤ 6*ε) : ‖A - uᴴ*v‖ ≤ 13*ε := by
  let b := vᴴ*w
  let c := wᴴ*u
  have he : (b*c)ᴴ = uᴴ*v := by
    unfold b c
    rw [Matrix.mul_assoc vᴴ w, ← Matrix.mul_assoc w wᴴ,unitSquare w hw,
      Matrix.one_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  have hx : ‖(B-b)*C‖ ≤ 6*ε := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rwa [hc,mul_one]
  have hy : ‖b*(C-c)‖ ≤ 6*ε := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rwa [show ‖b‖ = 1 from outerNorm v w hv hw,one_mul]
  have h := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel,
      ← Matrix.frobenius_norm_conjTranspose (B*C-b*c),conjTranspose_sub,he] at h
  have hh := (norm_add_le _ _).trans (add_le_add hd h)
  rw [sub_add_sub_cancel] at hh
  linarith

/-- All three normalized factors are near outer products of the same three
unit rows in cyclic order. This holds for every trace deficit. -/
theorem approximants (A B C : Matrix ι ι 𝕜)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1) :
    ∃ u v w : Matrix Unit ι 𝕜, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖A - uᴴ*v‖^2 ≤ 338 * (1 - RCLike.re (A * (B*C)).trace) ∧
      ‖B - vᴴ*w‖^2 ≤ 338 * (1 - RCLike.re (A * (B*C)).trace) ∧
      ‖C - wᴴ*u‖^2 ≤ 338 * (1 - RCLike.re (A * (B*C)).trace) := by
  let δ := 1 - RCLike.re (A * (B*C)).trace
  let ε := Real.sqrt (2*δ)
  have da := GrowthExact.defect A B C ha hb hc
  have db := GrowthExact.defect B C A hb hc ha
  have dc := GrowthExact.defect C A B hc ha hb
  obtain ⟨r, hr, hA⟩ := alignmentRow A B C ha hb hc
  obtain ⟨s, hs, hB⟩ := alignmentRow B C A hb hc ha
  obtain ⟨t, ht, hC⟩ := alignmentRow C A B hc ha hb
  rw [trace_mul_cycle'] at db hB
  rw [trace_mul_cycle',trace_mul_cycle'] at dc hC
  have hε : ε^2 = 2*δ := Real.sq_sqrt ((sq_nonneg _).trans da)
  have hε' : 0 ≤ ε := Real.sqrt_nonneg _
  have small {z : ℝ} (hz : z^2 ≤ 2*δ) : z ≤ ε := le_of_sq_le_sq (hz.trans_eq hε.symm) hε'
  obtain ⟨β,hβ,hb'⟩ := neighbor A B C s t hs ht ha hb (small db) (small hB) (small hC)
  obtain ⟨γ,hγ,hc'⟩ := neighbor B C A t r ht hr hb hc (small dc) (small hC) (small hA)
  let u := γ • r
  let v := star β • s
  have hu : ‖u‖ = 1 := by unfold u; rw [norm_smul,hγ,hr,one_mul]
  have hv : ‖v‖ = 1 := by unfold v; rw [norm_smul,norm_star,hβ,hs,one_mul]
  have hv' : ‖B - vᴴ*t‖ ≤ 6*ε := by
    unfold v
    rwa [conjTranspose_smul,star_star, Matrix.smul_mul]
  have hu' : ‖C - tᴴ*u‖ ≤ 6*ε := by unfold u; rwa [Matrix.mul_smul]
  have h := closeCycle A B C u v t hv ht hc (small da) hv' hu'
  have sqbound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 13*ε) : z^2 ≤ 338*δ := by
    have hh := pow_le_pow_left₀ hz hz' 2
    rw [mul_pow,hε] at hh
    linarith
  refine ⟨u,v,t,hu,hv,ht,sqbound (norm_nonneg _) h, ?_, ?_⟩
  · exact sqbound (norm_nonneg _) (hv'.trans (by linarith))
  · exact sqbound (norm_nonneg _) (hu'.trans (by linarith))

#print axioms approximants
end
end GrowthAligned
