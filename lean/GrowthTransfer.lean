import GrowthFractionRect

/-! Mapping coefficient lists to the complex numbers without increasing any span. -/
namespace GrowthTransfer
open Finset Matrix GrowthFraction GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)

theorem inclusion (𝕜 : Type) [RCLike 𝕜] :
    ∃ e : 𝕜 →+* ℂ, ∀ x, ‖e x‖ = ‖x‖ := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K:=𝕜) with h|h
  · refine ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom,fun x => ?_⟩
    change ‖((RCLike.realLinearIsometryEquiv h x : ℝ):ℂ)‖ = ‖x‖
    rw [Complex.norm_real,LinearIsometryEquiv.norm_map]
  exact ⟨(RCLike.complexRingEquiv h).toRingHom,
    fun x => (RCLike.complexLinearIsometryEquiv h).norm_map x⟩

variable (e : 𝕜 →+* ℂ)

omit [Fintype τ] in
theorem span (u : τ → ι → 𝕜) (s : Finset τ) :
    dim (fun t i => e (u t i)) s ≤ dim u s := by
  obtain ⟨P,hi,ht,hp⟩ := retain u s
  have he : (P.map e).trace = e P.trace := by simp [Matrix.trace,map_sum]
  have hw : P.map e * P.map e = P.map e := by rw [← Matrix.map_mul,hi]
  rw [trace_rank _ hw,trace_rank _ hi,map_natCast] at he
  rw [trace_rank _ hi,RCLike.natCast_re] at ht
  have hk : (P.map e).rank = P.rank := by exact_mod_cast he
  refine (dim_bound _ s (P.map e) ?_).trans_eq (by rw [hk,ht])
  intro t h
  funext i
  have hc := congrArg e (congrFun (hp t h) i)
  simpa only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply] using hc

theorem frob (h : ∀ x, ‖e x‖ = ‖x‖) (X : Matrix ι ι 𝕜) : ‖X.map e‖ = ‖X‖ := by
  simp only [Matrix.frobenius_norm_def,Matrix.map_apply,h]

omit [Fintype ι] in
theorem exact_map (A B C : τ → Matrix ι ι 𝕜) (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, term ((A t).map e) ((B t).map e) ((C t).map e) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
  have hh := congrArg e (congrArg (fun M => M (i,j,k) (l,m,o)) hid)
  simpa only [Matrix.sum_apply,term_apply,Matrix.map_apply,map_sum,map_mul,Matrix.one_apply,
    apply_ite e,map_zero,map_one] using hh

#print axioms inclusion
#print axioms span
#print axioms exact_map

end
end GrowthTransfer
