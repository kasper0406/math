import GrowthSigned

/-! Two rank charges and a bound from the Hermitian part of each remaining update. -/
namespace GrowthSigned
open Finset Matrix Module GrowthFraction
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u v : τ → I → 𝕜)
local notation "N" => (Fintype.card I : ℝ)

variable (U V : τ → Matrix I Unit 𝕜)
  (hid : ∑ t, U t * (V t)ᴴ = 1)
  (hu : ∀ (P : Matrix I I 𝕜) t, P *ᵥ u t = 0 → P * U t = 0)
  (hv : ∀ (P : Matrix I I 𝕜) t, P *ᵥ v t = 0 → P * V t = 0)
local notation "c" => (fun t => allowance (U t) (V t))


omit [Fintype τ] [DecidableEq I] in
include hu hv in
theorem erased (s t : Finset τ) (P : Matrix I I 𝕜) (ha : Pᴴ=P)
    (hp : ∀ i ∈ s, P *ᵥ u i = 0) (hq : ∀ i ∈ t, P *ᵥ v i = 0)
    (i : τ) (hi : i ∈ s ∪ t) : (P * (U i * (V i)ᴴ)).trace = 0 := by
  rcases mem_union.mp hi with h|h
  · rw [← Matrix.mul_assoc,hu _ _ (hp i h),Matrix.zero_mul,trace_zero]
  · have hh := congrArg Matrix.conjTranspose (hv _ _ (hq i h))
    rw [conjTranspose_mul,ha,conjTranspose_zero] at hh
    rw [trace_mul_comm,Matrix.mul_assoc,hh,Matrix.mul_zero,trace_zero]

include hu hv hid in
theorem raw (s t : Finset τ) : N ≤ dim u s + dim v t + ∑ i ∈ (s ∪ t)ᶜ, c i := by
  obtain ⟨P,ha,hi,ht,hp,hq⟩ := both u v s t
  apply ht.trans
  apply add_le_add_right
  have he : RCLike.re P.trace = ∑ i, RCLike.re (P * (U i * (V i)ᴴ)).trace := by
    rw [← map_sum,← Matrix.trace_sum,← Matrix.mul_sum,hid,Matrix.mul_one]
  rw [he,← sum_add_sum_compl (s ∪ t),sum_eq_zero (s:=s∪t)
    (fun i h => by rw [erased u v U V hu hv s t P ha hp hq i h,map_zero]),zero_add]
  exact sum_le_sum fun i _ => projection P ha hi _ _

include hu hv hid in
theorem cover (s t : Finset τ) :
    N ≤ dim u s + dim v t + ∑ i ∈ (s ∪ t)ᶜ, min 1 (c i) := by
  classical
  let a := ((s ∪ t)ᶜ).filter fun i => 1 ≤ c i
  have h : (s ∪ a ∪ t)ᶜ = (((s ∪ t)ᶜ).filter fun i => ¬ 1 ≤ c i) := by
    ext i
    simp only [a,mem_compl,mem_union,mem_filter]
    tauto
  have e : (∑ i ∈ (s ∪ t)ᶜ, min 1 (c i)) = a.card + ∑ i ∈ (s ∪ a ∪ t)ᶜ, c i := by
    rw [h,← sum_filter_add_sum_filter_not (s ∪ t)ᶜ (fun i => 1 ≤ c i)]
    congr 1
    · change ∑ i ∈ a, min 1 (c i) = (a.card:ℝ)
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) fun i hi => min_eq_left (mem_filter.mp hi).2]
      simp [a]
    · exact sum_congr rfl fun i hi => min_eq_right (not_le.mp (mem_filter.mp hi).2).le
  rw [e]
  linarith only [raw u v U V hid hu hv (s∪a) t,enlarge u s a]

#print axioms cover

end
end GrowthSigned
