import GrowthLensSparse
/-! Clipping after an arbitrary orthogonal projection. -/
namespace GrowthLens
open Matrix GrowthFrame GrowthAlignment GrowthSpread GrowthChord Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*}
  [Fintype I] [DecidableEq I] [Fintype τ]

theorem proj_clip (P : Matrix I I 𝕜) (ha : Pᴴ=P) (hi : P*P=P)
    (U V : τ → Matrix I Unit 𝕜) (hid : ∑ t, U t * (V t)ᴴ = 1) :
    RCLike.re P.trace ≤ ∑ t, min 1 (‖P*U t‖ * ‖V t‖) := by
  classical
  let p := fun t => ‖P*U t‖ * ‖V t‖
  let J := univ.filter fun t => 1 ≤ p t
  let X : Matrix I J 𝕜 := Matrix.of fun i t => (P*U t.val) i ()
  obtain ⟨H,ha',hi',hx,ht⟩ := GrowthSpread.projection X
  have hu (t : τ) (h : t ∈ J) : H * (P*U t) = P*U t := by
    ext i a
    cases a
    exact congrArg (fun M => M i ⟨t,h⟩) hx
  have he : RCLike.re H.trace ≤ ∑ t, if 1 ≤ p t then (1:ℝ) else 0 := by
    rw [Fintype.card_coe] at ht
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using ht
  have hp (t : τ) : (if 1 ≤ p t then (1:ℝ) else 0) +
      RCLike.re ((1-H) * (P * (U t * (V t)ᴴ))).trace ≤ min 1 (p t) := by
    rw [← Matrix.mul_assoc P,← Matrix.mul_assoc]
    split
    · next hh =>
      rw [min_eq_left hh,Matrix.sub_mul,Matrix.one_mul,
        hu t (mem_filter.mpr ⟨mem_univ t,hh⟩),sub_self, Matrix.zero_mul,trace_zero,map_zero,add_zero]
    · next hh =>
      rw [zero_add,min_eq_right (le_of_not_ge hh)]
      have hqa : (1-H)ᴴ = 1-H := by simp [ha']
      have hqi : (1-H)*(1-H)=1-H := by
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi',sub_self,sub_zero]
      exact (pairing _ _).trans (mul_le_mul_of_nonneg_right
        (le_of_sq_le_sq (proj_contract _ hqa hqi _) (norm_nonneg _)) (norm_nonneg _))
  have hs := sum_le_sum (s:=univ) (fun t _ => hp t)
  rw [sum_add_distrib,← map_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.mul_sum,
    hid,Matrix.mul_one, Matrix.sub_mul,Matrix.one_mul,trace_sub,map_sub] at hs
  have hj : RCLike.re (H*P).trace ≤ RCLike.re H.trace := by
    have hex := congrArg RCLike.re (rect_trace (P*H))
    rw [conjTranspose_mul,ha',ha,← Matrix.mul_assoc,Matrix.mul_assoc P H H,hi',
      trace_mul_cycle,hi,RCLike.ofReal_re,trace_mul_comm] at hex
    rw [← GrowthSpan.projection_norm_sq _ ha' hi']
    exact hex.le.trans (proj_contract P ha hi H)
  exact le_trans (by linarith only [he,hj]) hs

omit [Fintype τ] in
theorem away (x : τ → I → 𝕜) (J : Finset τ) :
    ∃ P : Matrix I I 𝕜, Pᴴ = P ∧ P*P = P ∧ (Fintype.card I : ℝ)-J.card ≤ RCLike.re P.trace ∧
      ∀ t ∈ J, ∀ i, ∑ j, P i j * x t j = 0 := by
  let X := Matrix.of fun i (t : J) => x t.val i
  obtain ⟨H,ha,hi,hx,ht⟩ := GrowthSpread.projection X
  refine ⟨1-H,by simp [ha],?_,?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,
      sub_self,sub_zero]
  · rw [Fintype.card_coe] at ht
    rw [trace_sub,trace_one,map_sub,RCLike.natCast_re]
    exact sub_le_sub_left ht _
  intro t h i
  have hh : (1-H)*X=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hx,sub_self]
  exact congrArg (fun M => M i ⟨t,h⟩) hh

#print axioms proj_clip
#print axioms away
end
end GrowthLens
