import SmithUnique

/-! Intrinsic attainable cost sets for nonzero full-cut presentations.
Equality persists under extension and at every finite stage. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {e : E} {side : V → Bool} {m : ℕ}

variable (S : Tables K owner r Q) (N : Bonds K r)


theorem cost_scalars (ht : ∀ x, ∃ i, T x i ≠ 0) (c : V → K)
    (hc : (∏ x, c x) = 1) (hs : ∀ x j, S x j = c x * T x j) :
    cost v owner r p S M = cost v owner r p T M := by
  have hn : ∀ x, c x ≠ 0 := fun x => prod_ne_zero_iff.mp
    (by rw [hc]; exact one_ne_zero : (∏ y, c y) ≠ 0) x (mem_univ x)
  have hz : (∑ x, Real.log (v (c x))) = 0 := by
    rw [← Real.log_prod (fun x _ => (NNReal.coe_pos.mpr (v.pos_iff.mpr (hn x))).ne'),
      ← NNReal.coe_prod,← map_prod,hc,map_one,NNReal.coe_one,Real.log_one]
  funext H
  have h (x) : vertex v (move owner r S H x) =
      Real.log (v (c x)) + vertex v (move owner r T H x) := by
    have hu : S x = fun j => c x * T x j := funext (hs x)
    unfold move
    rw [hu,scalar_vertex v _ (ht x) _ (hn x)]
  simp only [cost,h,sum_add_distrib,hz,zero_add]

theorem FullCuts.costs (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f)
    (he : evaluate owner r T M = evaluate owner r S N)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    Set.range (cost v owner r p T M) = Set.range (cost v owner r p S N) := by
  obtain ⟨G,c,hn,hc,hs⟩ := FullCuts.unique owner r T M S N h hr he a ha
  have hm : evaluate owner r (move owner r T G) (moveBonds r M G) a ≠ 0 := by
    rw [show evaluate owner r (move owner r T G) (moveBonds r M G) a =
      evaluate owner r T M a from evaluate_gauge owner r T M G a]
    exact ha
  rw [← cost_range v owner r p T M G,hn,
    cost_scalars v owner r p _ N S (nonzero_data owner r _ _ a hm).1 c hc hs]

variable {s : E → ℕ} (U : Tables K owner s Q) (W : Bonds K s)

/-- Neither initial widths nor the chosen pivot panels need agree. -/
theorem FullCuts.intrinsic (h : FullCuts owner r T M) (k : FullCuts owner s U W)
    (hr : ∀ f, 0 < r f) (hs : ∀ f, 0 < s f)
    (he : evaluate owner r T M = evaluate owner s U W)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    r = s ∧ Set.range (cost v owner r p T M) = Set.range (cost v owner s p U W) ∧
      orbitInf v owner r p T M = orbitInf v owner s p U W := by
  have h₀ := le_antisymm (FullCuts.le owner r T M h U W hs he)
    (FullCuts.le owner s U W k T M hr he.symm)
  subst s
  have h₁ := FullCuts.costs v owner r p T M U W h hr he a ha
  exact ⟨rfl,h₁,congrArg sInf h₁⟩

variable {L : Type} [Field L] (w : Valuation L ℝ≥0)

theorem FullCuts.extension_costs (φ : K →+* L)
    (h : FullCuts owner r T M) (k : FullCuts owner s U W)
    (hr : ∀ f, 0 < r f) (hs : ∀ f, 0 < s f)
    (he : evaluate owner r T M = evaluate owner s U W)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    Set.range (cost w owner r p (mapTables φ owner r T) (mapBonds φ r M)) =
      Set.range (cost w owner s p (mapTables φ owner s U) (mapBonds φ s W)) := by
  refine (FullCuts.intrinsic w owner r p _ _ _ _ (FullCuts.map owner r T M h φ)
    (FullCuts.map owner s U W k φ) hr hs ?_ a ?_).2.1
  · funext i
    rw [map_evaluate,map_evaluate,he]
  · rw [map_evaluate,map_ne_zero_iff _ φ.injective]
    exact ha

variable [Algebra K L]

theorem FullCuts.intrinsic_stages
    (h : FullCuts owner r T M) (k : FullCuts owner s U W)
    (hr : ∀ f, 0 < r f) (hs : ∀ f, 0 < s f)
    (he : evaluate owner r T M = evaluate owner s U W)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    stages owner r p T M w = stages owner s p U W w := by
  unfold stages
  apply iInf_congr
  intro F
  exact congrArg sInf (FullCuts.extension_costs owner r p T M U W
    (w.comap (algebraMap F.val L)) (algebraMap K F.val) h k hr hs he a ha)

end
end SmithGauge
