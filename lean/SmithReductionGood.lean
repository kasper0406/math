import SmithReductionIntegral

/-! Outside a single principal exceptional locus, the intrinsic price
equals the geometric support value for all weights at once. -/
namespace SmithGauge.Reduction
open Finset Matrix IsLocalRing
open scoped NNReal
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (F : (∀ x,Q x) → R) (N : E → ℕ)

theorem good (h : TreeIncidence owner) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0)
      (ψ : K →+* L), (∀ a, v (ψ (algebraMap R K a)) ≤ 1) →
      v (ψ (algebraMap R K d)) = 1 → DenseLengths v →
      ∀ w : E → ℝ, (∀ e, 0 < w e) → ∀ l : ℝ, 0 < l →
        treePrice v owner (fun x => ψ (algebraMap R K (F x))) w l =
          ↑(supportInf owner w (fun x => algebraMap R K (F x))) := by
  let X := fun x => algebraMap R K (F x)
  have hn : X i ≠ 0 :=
    (map_ne_zero_iff _ (Module.isTorsionFree_iff_algebraMap_injective.mp
      (inferInstance : Module.IsTorsionFree R K))).mpr hi
  obtain ⟨s,T,he,hf⟩ := generic_model owner h X i hn
  obtain ⟨a,ha,ha'⟩ := denominator owner s R T
  obtain ⟨b,hb,hb'⟩ := equality K owner F s h
  refine ⟨a*b*F i,mul_ne_zero (mul_ne_zero ha hb) hi,?_⟩
  intro L hL v ψ hR hd hv
  let ρ := (ψ.comp (algebraMap R K)).codRestrict v.valuationSubring hR
  let φ := (residue v.valuationSubring).comp ρ
  have hh : φ (a*b*F i) ≠ 0 := (SmithReduction.residue_ne_zero_iff v (ρ _)).mpr hd
  rw [map_mul,map_mul] at hh
  obtain ⟨hab,hi'⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hab
  have hu := ha' L v ψ ρ (fun _ => rfl) ha0
  let S : Tables v.valuationSubring owner s Q := fun j k => ⟨ψ (T j k),hu j k⟩
  have ht : evaluate owner s (fun j => castTable v (S j)) 1 = fun x => ψ (X x) := by
    funext x
    have hc := map_evaluate owner s T 1 ψ x
    rw [bonds_one,he] at hc
    exact hc
  have hr : evaluate owner s (fun j => residueTable v (S j)) 1 = fun x => φ (F x) := by
    funext x
    have hk : network owner s S x = ρ (F x) := by
      apply Subtype.ext
      change v.valuationSubring.subtype (network owner s S x) = _
      rw [← map_network]
      exact congrFun ht x
    exact (map_network owner s (residue _) S x).trans (congrArg (residue _) hk)
  have hg := hf.map owner s T 1 ψ
  rw [bonds_one] at hg
  exact hb' L v φ hb0 s (fun _ => le_rfl) S hr hg ψ ht hv i
    ((SmithReduction.residue_ne_zero_iff v (ρ _)).mp hi') (fun j => hR _)

#print axioms good

end
end SmithGauge.Reduction
