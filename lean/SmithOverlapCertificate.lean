import SmithOverlapResidue

/-! The three-arm presentation is minimizing with identity bonds,
for every vector of positive exponents and any lift of a residue nonsquare. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

abbrev residue (s : v.valuationSubring) : Residue v :=
  IsLocalRing.residue v.valuationSubring s

abbrev ones (K : Type) [Field K] (_ : L) (_ : D) : K := 1

theorem unit (s : v.valuationSubring) (x : V) :
    ∃ i, v (tables (R := v.valuationSubring) s x i : K) = 1 := by
  cases x with
  | none =>
    refine ⟨(0,fun h => plane 1 (some (middle.symm h))),?_⟩
    change v (center (R := v.valuationSubring) s (fun h => plane 1 (some (middle.symm h))) : K) = 1
    rw [center_val,explicit]
    simp [direct,plane]
  | some e =>
    exact ⟨(0,fun _ => 0),by simp [tables]⟩

theorem certified (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (a : L → ℝ) (ha : ∀ i, 0 < a i) :
    Certified v own dim a (tables s) (ones K) law := by
  refine ⟨ha,fun _ _ => one_ne_zero,unit v s,?_,?_⟩
  · intro l i
    simp [ones,law,uniform,D,dim]
  intro x
  rw [reduce]
  cases x with
  | none => exact central v _ hs
  | some i => exact leaf v _ i

theorem prepared (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (a : L → ℝ) (ha : ∀ i, 0 < a i) :
    Prepared v own dim a (tables (s : K)) (edges K) 1 (tables s) (ones K) law := by
  have hc := certified v s hs a ha
  refine ⟨hc.perfect,hc.unit,hc.law,1,fun _ => 1,fun _ => one_ne_zero,?_,?_,rfl⟩
  · funext i; simp [moveBonds,pair,edges,diagBonds]
  rw [cast]
  funext x i
  simp [move,act_one]

theorem minimum (s : v.valuationSubring) (hs : ∀ t : Residue v, t^2 ≠ residue v s)
    (a : L → ℝ) (ha : ∀ i, 0 < a i) (G : Moves K dim) :
    cost v own dim a (tables (s : K)) (edges K) 1 ≤
      cost v own dim a (tables (s : K)) (edges K) G := by
  rw [← cast v s]
  have hc := certified v s hs a ha
  exact (certified_attain v _ _ _ _ _ _ hc).le.trans (certified_bound v _ _ _ _ _ _ hc G)

#print axioms minimum
#print axioms prepared
end
end SmithGauge.InseparableStar
