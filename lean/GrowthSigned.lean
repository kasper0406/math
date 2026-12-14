import GrowthFractionRect

/-! A common annihilator for two sets of columns. -/
namespace GrowthSigned
open Finset Matrix Module GrowthFraction
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u v : τ → I → 𝕜)
local notation "N" => (Fintype.card I : ℝ)

omit [Fintype τ] [DecidableEq τ] in
theorem both (s t : Finset τ) :
    ∃ P : Matrix I I 𝕜, Pᴴ=P ∧ P*P=P ∧ N ≤ dim u s + dim v t + RCLike.re P.trace ∧
      (∀ i ∈ s, P *ᵥ u i = 0) ∧ (∀ i ∈ t, P *ᵥ v i = 0) := by
  classical
  let e : (I → 𝕜) → I → 𝕜 := id
  let x := s.image u
  let y := t.image v
  obtain ⟨P,ha,hi,ht,hp⟩ := kernel e (x∪y)
  have he : dim e x = dim u s := by unfold dim space x e; rw [Set.image_id,Finset.coe_image]
  have hf : dim e y = dim v t := by unfold dim space y e; rw [Set.image_id,Finset.coe_image]
  refine ⟨P,ha,hi,?_,fun i h => hp _ (mem_union_left _ (mem_image_of_mem u h)),
    fun i h => hp _ (mem_union_right _ (mem_image_of_mem v h))⟩
  have hn : 0 ≤ dim e (x ∩ y) := by unfold dim; positivity
  linarith only [ht,he,hf,submod e x y,hn]

omit [Fintype τ] [DecidableEq I] in
theorem enlarge (s a : Finset τ) :
    dim u (s ∪ a) ≤ dim u s + a.card := by
  have hn : 0 ≤ dim u (s ∩ a) := by unfold dim; positivity
  linarith only [submod u s a,GrowthFraction.card u a,hn]

def allowance (X Y : Matrix I Unit 𝕜) : ℝ :=
  (‖X‖ * ‖Y‖ + RCLike.re (X*Yᴴ).trace)/2

theorem bounds (X Y : Matrix I Unit 𝕜) :
    0 ≤ allowance X Y ∧ allowance X Y ≤ ‖X‖ * ‖Y‖ := by
  have h := GrowthSpread.signed_projection (1 : Matrix I I 𝕜) (by simp) (by simp) X Y
  simp only [sub_self, Matrix.zero_mul,trace_zero,map_zero] at h
  exact ⟨h,by unfold allowance; linarith only [GrowthSpread.pairing X Y]⟩

theorem projection (P : Matrix I I 𝕜) (ha : Pᴴ=P) (hi : P*P=P) (X Y : Matrix I Unit 𝕜) :
    RCLike.re (P * (X*Yᴴ)).trace ≤ allowance X Y := by
  have h := GrowthSpread.signed_projection (1-P) (by simp [ha])
    (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]) X Y
  rwa [sub_sub_cancel] at h

#print axioms both
#print axioms projection

end
end GrowthSigned
