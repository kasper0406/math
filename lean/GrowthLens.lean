import GrowthChordSignal
import GrowthSpread

/-! Resolution of a near-identity by rank-one maps. The residual pays its
squared Frobenius norm. Each rank-one update pays at most one. -/
namespace GrowthLens
open Matrix GrowthFrame GrowthAlignment GrowthSpread GrowthChord Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {I τ : Type*}
  [Fintype I] [DecidableEq I] [Fintype τ]

theorem residual (Q E : Matrix I I 𝕜) (ha : Qᴴ = Q) (hi : Q*Q=Q) :
    2 * RCLike.re (Q * E).trace ≤ RCLike.re Q.trace + ‖E‖^2 := by
  have he := congrArg RCLike.re (rect_trace (Q-E))
  rw [conjTranspose_sub,ha,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hi,
    trace_sub,trace_sub,trace_sub,rect_trace E,
    show Q * Eᴴ = (E*Q)ᴴ by rw [conjTranspose_mul,ha], trace_conjTranspose,trace_mul_comm E Q] at he
  simp only [map_sub,RCLike.ofReal_re, RCLike.star_def,RCLike.conj_re] at he
  linarith only [he,sq_nonneg ‖Q-E‖]

theorem robust (U V : τ → Matrix I Unit 𝕜) :
    (Fintype.card I : ℝ) ≤ ‖(1 : Matrix I I 𝕜) - ∑ t, U t * (V t)ᴴ‖^2 +
      ∑ t, min 1 (‖U t‖ * ‖V t‖ + RCLike.re (U t * (V t)ᴴ).trace) := by
  classical
  let p := fun t => ‖U t‖ * ‖V t‖ + RCLike.re (U t * (V t)ᴴ).trace
  let J := univ.filter fun t => 1 ≤ p t
  let X : Matrix I J 𝕜 := Matrix.of fun i t => U t i ()
  obtain ⟨H,ha,hi,hx,ht⟩ := GrowthSpread.projection X
  have hu (t : τ) (h : t ∈ J) : H * U t = U t := by
    ext i a
    cases a
    exact congrArg (fun M => M i ⟨t,h⟩) hx
  have he : RCLike.re H.trace ≤ ∑ t, if 1 ≤ p t then (1:ℝ) else 0 := by
    rw [Fintype.card_coe] at ht
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using ht
  have hp (t : τ) : (if 1 ≤ p t then (1:ℝ) else 0) +
      2 * RCLike.re ((1-H) * (U t * (V t)ᴴ)).trace ≤ min 1 (p t) := by
    split
    · next hh =>
      rw [min_eq_left hh,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
        hu t (mem_filter.mpr ⟨mem_univ t,hh⟩),sub_self, Matrix.zero_mul,trace_zero,map_zero,
        mul_zero,add_zero]
    · next hh =>
      rw [zero_add,min_eq_right (le_of_not_ge hh)]
      unfold p
      linarith only [signed_projection H ha hi (U t) (V t)]
  have hs := sum_le_sum (s:=univ) (fun t _ => hp t)
  rw [sum_add_distrib,← mul_sum,← map_sum,← Matrix.trace_sum,← Matrix.mul_sum] at hs
  have hq : (1-H)*(1-H)=1-H := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have hr := residual (1-H) (1-∑ t, U t * (V t)ᴴ) (by simp [ha]) hq
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_sub,trace_one,map_sub,map_sub,
    RCLike.natCast_re] at hr
  change _ ≤ _ + ∑ t, min 1 (p t)
  linarith only [hr,hs,he]

#print axioms robust
end
end GrowthLens
