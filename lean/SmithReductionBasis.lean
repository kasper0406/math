import SmithReductionPrice

/-! A single presentation over the generic field with identity bonds. -/
namespace SmithGauge.Reduction
open Finset Matrix IsLocalRing
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]

theorem generic_model (h : TreeIncidence owner) (X : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : X i ≠ 0) :
    ∃ (s : E → ℕ) (T : Tables K owner s Q), evaluate owner s T 1 = X ∧
      FullCuts owner s T 1 := by
  classical
  obtain ⟨s,S,M,he,hf⟩ := h.minimal (1 : Valuation K ℝ≥0) owner X i hi
  have hr := widths_pos owner s S M i (by rw [he]; exact hi)
  let W : Moves K s := fun u => if u.2 then
    ((Matrix.isUnit_iff_isUnit_det (M u.1)).mpr (isUnit_iff_ne_zero.mpr
      (hf.invertible owner s S M hr u.1).1)).unit else 1
  have hb : (fun e => pair (M e) (W (e,false)) (W (e,true))) = (1 : Bonds K s) := by
    funext e
    apply identity_pair
    change M e = (1 : Matrix _ _ K)ᵀ * M e
    rw [transpose_one,Matrix.one_mul]
  have ha : evaluate owner s (move owner s S W) 1 = evaluate owner s S M := by
    rw [← hb]
    exact funext (evaluate_gauge owner s S M W)
  refine ⟨s,_,ha.trans he,?_⟩
  unfold FullCuts
  rw [ha]
  exact hf

omit [Fintype E] [DecidableEq E] in
theorem bonds_one (ψ : K →+* L) : mapBonds ψ r 1 = 1 := by
  funext e
  ext i j : 1
  simp [mapBonds,Matrix.one_apply]

#print axioms generic_model

end
end SmithGauge.Reduction
