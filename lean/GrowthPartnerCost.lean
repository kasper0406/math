import GrowthPartner

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

def table (x : τ → V) : Matrix J τ 𝕜 := of fun i t => x t i ()

omit [DecidableEq J] [Fintype J] in
theorem batch_swapped (x y : τ → V) (s : Finset τ) :
    (batch x y s)ᵀ = batch y x s := by
  simp [batch,transpose_sum,transpose_mul]

variable [Fintype τ]

omit [DecidableEq J] in
theorem rank_left (x y : τ → V) (s : Finset τ) :
    (batch x y s).rank ≤ (table x).rank := by
  classical
  let Z : Matrix τ J 𝕜 := of fun t i => if t ∈ s then y t i () else 0
  have he : batch x y s = table x * Z := by
    ext i j : 1
    simp [batch,Matrix.sum_apply,Matrix.mul_apply,table,Z,mul_ite]
  rw [he]
  exact rank_mul_le_left _ _

omit [Fintype τ] in
theorem rank_card (x y : τ → V) (s : Finset τ) :
    (batch x y s).rank ≤ s.card := by
  apply (GrowthSpill.rank_sum _ s).trans
  apply le_trans (b := ∑ _ ∈ s, 1)
  · apply sum_le_sum
    intro t _
    exact (rank_mul_le_left (x t) _).trans (by simpa using rank_le_card_width (x t))
  simp

omit [Fintype τ] in
theorem clip (K : M) (x y : τ → V) (s : Finset τ) {d : ℝ} (hd : 0 ≤ d)
    (h : ‖K + batch x y s + (d:𝕜) • (1:M)‖ ≤ Real.sqrt q * (d/8)) :
    7/8*d*q ≤ d*K.rank + ∑ t ∈ s, min d (‖x t‖ * ‖y t‖) := by
  classical
  let b := s.filter fun t => d ≤ ‖x t‖ * ‖y t‖
  have hb : b ⊆ s := filter_subset _ _
  have he : batch x y b + batch x y (s \ b) = batch x y s :=
    (add_comm _ _).trans (sum_sdiff hb)
  have hm : (∑ t ∈ s, min d (‖x t‖ * ‖y t‖)) =
      d*b.card + ∑ t ∈ s \ b, ‖x t‖ * ‖y t‖ := by
    rw [← sum_sdiff hb,add_comm]
    have h₁ : ∑ t ∈ b, min d (‖x t‖ * ‖y t‖) = ∑ _ ∈ b, d :=
      sum_congr rfl fun t ht => min_eq_left (mem_filter.mp ht).2
    rw [h₁,sum_const,nsmul_eq_mul,mul_comm]
    congr 1
    apply sum_congr rfl
    intro t ht
    obtain ⟨ht,hb'⟩ := mem_sdiff.mp ht
    exact min_eq_right (not_le.mp (fun h => hb' (mem_filter.mpr ⟨ht,h⟩))).le
  have hr := raw (K+batch x y b) x y (s \ b) (d:=d) (by rwa [add_assoc K,he])
  have hk := (GrowthSpill.rank_add K (batch x y b)).trans (Nat.add_le_add_left (rank_card _ _ b) _)
  have hc : ((K+batch x y b).rank : ℝ) ≤ K.rank + (b.card:ℝ) := by exact_mod_cast hk
  rw [hm]
  linarith only [hr,mul_le_mul_of_nonneg_left hc hd]

#print axioms clip

end
end GrowthPartner
