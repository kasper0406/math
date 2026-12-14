import GrowthSignedCover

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


omit [Fintype τ] [DecidableEq τ] [DecidableEq I] [Fintype I] in
theorem empty : dim u ∅ = 0 := le_antisymm (by simpa using GrowthFraction.card u ∅)
  (by unfold dim; positivity)

omit [Fintype τ] [DecidableEq τ] [DecidableEq I] in
theorem top (s : Finset τ) : dim u s ≤ N :=
  Nat.cast_le.mpr ((Submodule.finrank_le (space u s)).trans_eq (finrank_pi _))

include hu hv hid in
theorem full : dim u univ = N ∧ dim v univ = N := by
  constructor
  · have hh := raw u v U V hid hu hv univ ∅
    rw [empty,add_zero,union_empty,compl_univ,sum_empty,add_zero] at hh
    exact le_antisymm (top _ _) hh
  · have hh := raw u v U V hid hu hv ∅ univ
    rw [empty,zero_add,empty_union,compl_univ,sum_empty,add_zero] at hh
    exact le_antisymm (top _ _) hh

omit [DecidableEq τ] [DecidableEq I] in
theorem normalize (w x : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ min 1 (w t)) (hs : ∑ t, x t = N)
    (hb : ∀ a, ∑ i ∈ a, x i ≤ dim u a) (hN : 0 < N) : Law u w (fun t => x t / N) := by
  have hf (t) : N * (x t/N) = x t := by field_simp
  exact ⟨by rw [← sum_div,hs,div_self hN.ne'],
    fun t => ⟨div_nonneg (hx t).1 hN.le,(hf t).le.trans (hx t).2⟩,
    fun s => by rw [mul_sum];simpa only [hf] using hb s⟩

omit [DecidableEq τ] [DecidableEq I] in
theorem relax {p f w : τ → ℝ} (h : Law u f p) (hfw : ∀ i, f i ≤ w i) : Law u w p :=
  ⟨h.1,fun t => ⟨(h.2.1 t).1,(h.2.1 t).2.trans (min_le_min le_rfl (hfw t))⟩,h.2.2⟩

#print axioms full

end
end GrowthSigned
