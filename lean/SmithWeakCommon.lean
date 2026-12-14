import SmithWeakSum

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V)
    {Q : V → Type} [∀ x, Fintype (Q x)]

variable {S : Type} [Nonempty S] (v : S → Valuation K ℝ≥0)
    {B : S → Type} [∀ i, Field (B i)]
    (w : ∀ i, Valuation (B i) ℝ≥0) (φ : ∀ i, K →+* B i)
    (hφ : ∀ i x, w i (φ i x) = v i x)
    (hD : ∀ i, DenseImage (w i) (φ i))
    (hn : ∀ i, (absolute (v i)).IsNontrivial)
    (hd : Pairwise fun i j => ¬(absolute (v i)).IsEquiv (absolute (v j)))
    [Fintype S] (F : (∀ x,Q x) → K)
    (h : TreeIncidence owner) (hf : F ≠ 0)

include hφ hD hn hd h hf in
/-- The same ground-field presentation works for all positive parameters.
Only the list of places must be fixed in the simultaneous optimization. -/
theorem common :
    ∃ (r : E → ℕ) (T : Tables K owner r Q) (M : Bonds K r),
      FullCuts owner r T M ∧ evaluate owner r T M = F ∧
      ∀ p : S → E → ℝ, (∀ i e, 0 < p i e) →
      ∀ μ : S → ℝ, (∀ i, 0 ≤ μ i) →
        (⨅ G : Moves K r, ∑ i, μ i * cost (v i) owner r (p i) T M G) =
        ∑ i, μ i * treeInf (w i) owner (p i) (fun x => φ i (F x)) := by
  obtain ⟨i⟩ := ‹Nonempty S›
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
  obtain ⟨r,T,M,he,hc⟩ := h.minimal (v i) owner F a ha
  have hh := weak v hn hd w φ hφ hD
  exact ⟨r,T,M,hc,he,fun p hp => weighted owner r T M v w φ hφ hh p hp F hc he a ha⟩

#print axioms common

end
end SmithGauge.Weak
