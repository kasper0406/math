import SmithReductionNet
import SmithReductionUniform

/-! A uniform lower bound for all local parameters and weights, with
equality on primitive integral full-cut models over dense length groups. -/
namespace SmithGauge.Reduction
open Finset
open scoped NNReal
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (F : (∀ x,Q x) → R) (N : E → ℕ)

theorem lower :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0)
      (φ : R →+* Residue v), φ d ≠ 0 →
      ∀ s : E → ℕ, (∀ e, s e ≤ N e) →
      ∀ T : Tables v.valuationSubring owner s Q,
      evaluate owner s (fun x => residueTable v (T x)) 1 = (fun i => φ (F i)) →
      FullCuts owner s (fun x => castTable v (T x)) 1 →
      ∀ X : (∀ x,Q x) → L, evaluate owner s (fun x => castTable v (T x)) 1 = X →
      ∀ i, X i ≠ 0 → ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
      ∀ H ∈ lowerBounds (supportValues owner w (fun x => algebraMap R K (F x))),
        ↑H ≤ treePrice v owner X w l := by
  obtain ⟨d,hd,h⟩ := costs K owner F N
  refine ⟨d,hd,?_⟩
  intro L hL v φ hp s hs T he hf X ht i hi w hw l hl H hH
  rw [treePrice_nonzero v owner X w l (fun ha => hi (congrFun ha _)),WithBot.coe_le_coe]
  subst X
  rw [treeInf,hf.all_inf v owner s _ _ _ (fun e => div_pos hl (hw e)) i hi,
      ← div_le_iff₀' hl,orbitInf]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨D,rfl⟩
  obtain ⟨B,z,m,hb,hc,hu⟩ := local_scores v owner s T (widths_pos owner s _ 1 i hi) D hl hw
  rw [div_le_iff₀' hl]
  exact (hH (h (Residue v) φ hp s hs B (hb.trans he) z m hc w)).trans hu

theorem equality (h : TreeIncidence owner) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0)
      (φ : R →+* Residue v), φ d ≠ 0 →
      ∀ s : E → ℕ, (∀ e, s e ≤ N e) →
      ∀ T : Tables v.valuationSubring owner s Q,
      evaluate owner s (fun x => residueTable v (T x)) 1 = (fun i => φ (F i)) →
      FullCuts owner s (fun x => castTable v (T x)) 1 →
      ∀ ψ : K →+* L, evaluate owner s (fun x => castTable v (T x)) 1 =
        (fun i => ψ (algebraMap R K (F i))) →
      DenseLengths v → ∀ i, v (ψ (algebraMap R K (F i))) = 1 →
      (∀ j, v (ψ (algebraMap R K (F j))) ≤ 1) →
      ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
        treePrice v owner (fun x => ψ (algebraMap R K (F x))) w l =
          ↑(supportInf owner w (fun x => algebraMap R K (F x))) := by
  obtain ⟨d,hd,hb⟩ := lower K owner F N
  refine ⟨d,hd,?_⟩
  intro L hL v φ hp s hs T he hf ψ ht hv i hi hm w hw l hl
  let X := fun x => algebraMap R K (F x)
  have hn : ψ (X i) ≠ 0 := v.ne_zero_iff.mp (by rw [show v (ψ (X i)) = 1 from hi]; exact one_ne_zero)
  have hx : ∀ j, v (ψ (X j)) ≤ v (ψ (X i)) := fun j => (hm j).trans hi.ge
  obtain ⟨u,_,_,hu,_⟩ := h.support_upper v owner w (fun x => ψ (X x)) hv hw i hn hx
  rw [support_same owner w X ψ] at hu
  refine le_antisymm ?_ (hb L v φ hp s hs T he hf (fun x => ψ (X x)) ht i hn w hw l hl _
    (fun _ hy => csInf_le ⟨u,hu⟩ hy))
  have hg := h.geometric_price owner w X ψ v hv hw i ((map_ne_zero_iff ψ ψ.injective).mp hn)
    hx l hl
  rw [show v (ψ (X i)) = 1 from hi,NNReal.coe_one,Real.log_one,mul_zero,add_zero] at hg
  exact hg

#print axioms lower
#print axioms equality

end
end SmithGauge.Reduction
