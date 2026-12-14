import GrowthFractionRank

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (u : τ → I → 𝕜)
open Submodule
local notation "N" => (Fintype.card I : ℝ)

variable (c : τ → ℝ)
  (U W : τ → Matrix I Unit 𝕜)
  (hid : ∑ t, U t * (W t)ᴴ = 1)
  (hc : ∀ t, ‖U t‖ * ‖W t‖ ≤ c t)
  (hu : ∀ (P : Matrix I I 𝕜) t, P *ᵥ u t = 0 → P * U t = 0)

include hid hc hu in
theorem capacity (s : Finset τ) :
    N ≤ dim u s + ∑ t ∈ sᶜ, min 1 (c t) := by
  obtain ⟨P,ha,hi,ht,hp⟩ := kernel u s
  rw [← sub_le_iff_le_add',← ht]
  apply (GrowthLens.proj_clip P ha hi U W hid).trans
  rw [← sum_add_sum_compl s]
  have hz : (∑ t ∈ s, min 1 (‖P * U t‖ * ‖W t‖)) = 0 := by
    exact sum_eq_zero fun t h => by simp [hu P t (hp t h)]
  rw [hz,zero_add]
  refine sum_le_sum fun t _ => min_le_min le_rfl ?_
  exact (mul_le_mul_of_nonneg_right
    (le_of_sq_le_sq (GrowthFrame.proj_contract P ha hi _) (norm_nonneg _))
    (norm_nonneg _)).trans (hc t)

def Law (p : τ → ℝ) : Prop :=
  (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t ∧ N * p t ≤ min 1 (c t)) ∧
  ∀ s, N * ∑ t ∈ s, p t ≤ dim u s

include hid hc hu in
theorem law (hN : 0 < N) : ∃ p : τ → ℝ, Law u c p := by
  have hh := capacity u c U W hid hc hu
  have he : dim u univ = N := by
    have hl := hh univ
    simp only [compl_univ,sum_empty,add_zero] at hl
    apply le_antisymm _ hl
    exact Nat.cast_le.mpr ((Submodule.finrank_le (space u univ)).trans_eq (finrank_pi _))
  have hz : dim u ∅ = 0 := le_antisymm (by simpa using card u ∅) (by unfold dim; positivity)
  obtain ⟨x,hx,hb,hs⟩ := packing (dim u) (fun t => min 1 (c t)) hz (by intro; unfold dim; positivity)
    (fun t => le_min zero_le_one ((by positivity : 0 ≤ ‖U t‖*‖W t‖).trans (hc t)))
    (submod u) (by rwa [he])
  rw [he] at hs
  have hf (t) : N * (x t/N) = x t := by field_simp
  exact ⟨fun t => x t / N,by rw [← sum_div,hs,div_self hN.ne'],
    fun t => ⟨div_nonneg (hx t).1 hN.le,(hf t).le.trans (hx t).2⟩,
    fun s => by rw [mul_sum];simpa only [hf] using hb s⟩

#print axioms law

end
end GrowthFraction
