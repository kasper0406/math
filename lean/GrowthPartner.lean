import GrowthVolumeFamily

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

omit [DecidableEq J] in
theorem single (P : M) (h : Orth P) (x y : V) :
    RCLike.re (P * (x * yᵀ)).trace ≤ ‖x‖ * ‖y‖ := by
  have ht (B : Matrix Unit Unit 𝕜) : ‖B.trace‖ = ‖B‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Matrix.trace,rowSquare]
  rw [← Matrix.mul_assoc,trace_mul_comm]
  apply (RCLike.re_le_norm _).trans
  rw [ht,mul_comm]
  apply (frobenius_norm_mul _ _).trans
  rw [frobenius_norm_transpose]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (proj_contract _ h.1 h.2 _) (norm_nonneg _))
    (norm_nonneg _)

def batch (x y : τ → V) (s : Finset τ) : M := ∑ t ∈ s, x t * (y t)ᵀ

theorem raw (K : M) (x y : τ → V) (s : Finset τ) {d : ℝ}
    (h : ‖K + batch x y s + (d:𝕜) • (1:M)‖ ≤ Real.sqrt q * (d/8)) :
    7/8*d*q ≤ d*K.rank + ∑ t ∈ s, ‖x t‖ * ‖y t‖ := by
  obtain ⟨H,ha,hi,hu,hn⟩ := GrowthSpill.image_proj K
  let P := 1-H
  have hp : Orth P := GrowthVolume.compl _ ⟨ha,hi⟩
  have ht : RCLike.re P.trace = q - K.rank := by
    rw [GrowthSpan.projection_norm_sq _ ha hi] at hn
    rw [show P = 1-H from rfl,trace_sub,map_sub,trace_one,RCLike.natCast_re,hn]
  have hw : ‖P‖ ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    rw [GrowthSpan.projection_norm_sq _ hp.1 hp.2,ht]
    simp
  have he := (GrowthCut.trace_bound P _).trans (mul_le_mul hw h (norm_nonneg _) (by positivity))
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity),Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,show P*K = 0 by rw [show P = 1-H from rfl,Matrix.sub_mul,Matrix.one_mul,hu,sub_self],
    zero_add,trace_add,trace_smul,smul_eq_mul,map_add,RCLike.re_ofReal_mul,ht] at he
  have hl : -RCLike.re (P * batch x y s).trace ≤ ∑ t ∈ s, ‖x t‖ * ‖y t‖ := by
    simp only [batch,Matrix.mul_sum,trace_sum,map_sum,← sum_neg_distrib]
    apply sum_le_sum
    intro t _
    simpa using single P hp (-x t) (y t)
  linarith

#print axioms raw

end
end GrowthPartner
