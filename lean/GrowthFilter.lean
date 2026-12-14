import GrowthJointResolve

/-! A common log bound for a family closed upwards and under coordinatewise
geometric means. Work in the closure so no minimizer in the parameter space is needed. -/
namespace GrowthFilter
open Finset Filter Topology Real
noncomputable section

variable {τ : Type} [Fintype τ]
local notation "F" => τ → ℝ

def mix (x y : F) : F := fun i => √(x i*y i)

variable (C : Set (τ → ℝ))
    (hn : ∀ x ∈ C, ∀ i, 0 ≤ x i)
    (hm : ∀ x ∈ C, ∀ y ∈ C, mix x y ∈ C)

omit [Fintype τ] in
theorem persistent {f : (τ → ℝ) → ℝ} (hf : Continuous f) {b : ℝ} (h : ∀ x ∈ C, b ≤ f x)
    (x : F) (hx : x ∈ closure C) : b ≤ f x :=
  closure_minimal (t:={x | b ≤ f x}) (fun z hz => h z hz) (isClosed_le continuous_const hf) hx

omit [Fintype τ] in
include hm in
theorem closed_mix (x y : F) (hx : x ∈ closure C) (hy : y ∈ closure C) :
    mix x y ∈ closure C := by
  have hh : Continuous (fun z : (τ → ℝ) × (τ → ℝ) => mix z.1 z.2) := by
    unfold mix
    fun_prop
  have ht := (isClosed_closure (s:=C)).preimage hh
  have hb : (x,y) ∈ closure (C ×ˢ C) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  refine closure_minimal (s:=C ×ˢ C) ?_ ht hb
  exact fun z hz => subset_closure (hm z.1 hz.1 z.2 hz.2)

include hn in
theorem best (hc : C.Nonempty) :
    ∃ q ∈ closure C, (∀ i, 0 ≤ q i) ∧ ∀ x ∈ closure C, ∑ i, q i ≤ ∑ i, x i := by
  have hnn (x : F) (hx : x ∈ closure C) (i : τ) : 0 ≤ x i :=
    persistent C (continuous_apply i) (fun u hu => hn u hu i) x hx
  obtain ⟨z,hz⟩ := hc
  let f (x : F) := ∑ i, x i
  have he (x : F) (hx : x ∈ closure C) (hf : f x ≤ f z) :
      x ∈ Set.Icc (0 : F) (fun _ => f z) :=
    ⟨hnn x hx,fun i => (single_le_sum (f:=x) (fun j _ => hnn x hx j) (mem_univ i)).trans hf⟩
  obtain ⟨q,hq,hb⟩ := (isCompact_Icc.inter_right (isClosed_closure (s:=C))).exists_isMinOn
    ⟨z,he z (subset_closure hz) le_rfl,subset_closure hz⟩
    (f:=f) (by unfold f; fun_prop)
  refine ⟨q,hq.2,hnn _ hq.2,fun x hx => ?_⟩
  rcases le_total (f x) (f z) with h|h
  · exact hb ⟨he x hx h,hx⟩
  · exact le_trans (hb ⟨he z (subset_closure hz) le_rfl,subset_closure hz⟩) h

#print axioms best
#print axioms closed_mix

end
end GrowthFilter
