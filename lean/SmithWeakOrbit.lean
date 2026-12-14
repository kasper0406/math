import SmithWeakAbsolute

namespace SmithGauge.Weak
open Matrix IsLocalRing Finset
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

theorem left (v : Valuation K ℝ≥0) (p : E → ℝ)
    (G : Moves K r) (U : Moves v.valuationSubring r) :
    cost v owner r p T M ((fun e => iso v (U e))*G) = cost v owner r p T M G := by
  unfold cost move logCost
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro x _
    simp only [Pi.mul_apply,act_mul]
    by_cases h : ∃ a, move owner r T G x a ≠ 0
    · exact vertex_iso v (fun i : Ends owner x => U i.val) (move owner r T G x) h
    · push Not at h
      have he : move owner r T G x = 0 := funext h
      change vertex v (act (fun i : Ends owner x => iso v (U i.val)) (move owner r T G x)) =
        vertex v (move owner r T G x)
      rw [he,show act (fun i : Ends owner x => iso v (U i.val))
          (0 : Slot (Q x) (Width owner r x) → K) = 0 by ext; simp [act]]
  · intro e _
    simp only [Pi.mul_apply,pair_mul,power_iso]

variable {S : Type} [Nonempty S] (v : S → Valuation K ℝ≥0)
    {B : S → Type} [∀ i, Field (B i)]
    (w : ∀ i, Valuation (B i) ℝ≥0) (φ : ∀ i, K →+* B i)
    (hφ : ∀ i x, w i (φ i x) = v i x) (hD : Approx w φ)

include hD hφ in
theorem realize (G : ∀ i, Moves (B i) r) :
    ∃ H : Moves K r, ∀ i, ∀ p : E → ℝ,
      cost (v i) owner r p T M H =
        cost (w i) owner r p (mapTables (φ i) owner r T) (mapBonds (φ i) r M) (G i) := by
  obtain ⟨H,h⟩ := moves r w φ hD G
  refine ⟨H,fun i p => ?_⟩
  obtain ⟨U,hu⟩ := h i
  rw [← map_cost (v i) (w i) (φ i) (hφ i),hu,left]

include hD hφ in
theorem ranges (i : S) (p : E → ℝ) :
    Set.range (cost (v i) owner r p T M) =
      Set.range (cost (w i) owner r p (mapTables (φ i) owner r T) (mapBonds (φ i) r M)) := by
  classical
  refine Set.Subset.antisymm (range_subset _ _ _ (hφ i) _ _ _ _ _) ?_
  rintro _ ⟨G,rfl⟩
  obtain ⟨H,hH⟩ := realize owner r T M v w φ hφ hD
    (Function.update (fun j => (1 : Moves (B j) r)) i G)
  exact ⟨H,by simpa using hH i p⟩

#print axioms realize
#print axioms ranges

end
end SmithGauge.Weak
