import SmithRootOblique

/-! Exact W price and additivity with any second tensor on a star.
No separability or perfection hypothesis is imposed. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

open Ultra
variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {a : L → ℝ} {r : ℝ} (h : Fit a r)

theorem mapped_tables (c : K) :
    mapTables (emb v) own dim (tables c) = tables (emb v c) :=
  funext fun x => funext (tables_map (emb v) c x)

theorem mapped_edges : mapBonds (emb v) dim (edges K) = edges (Ext v) := by
  funext i
  simp [mapBonds,edges,diagBonds]

theorem realize (hv : DenseLengths v) (hr : 0 < r) :
    ∃ t : (Ext v)ˣ, (norm v (t:Ext v) : ℝ) = r := by
  obtain ⟨t,ht⟩ := all_lengths v hv (Real.log r)
  exact ⟨t,Real.log_injOn_pos (NNReal.coe_pos.mpr ((norm v).pos_iff.mpr t.ne_zero)) hr ht⟩

include h in
theorem W_inf (hv : DenseLengths v) :
    treeInf v own a (funVal (0:K)) = objective a r := by
  obtain ⟨t,ht⟩ := realize v hv h.pos
  have hp := normalized (norm v) h t ht
  rw [← value (0:K),treeInf,FullCuts.all_inf v own dim a _ _ (cuts _) h.positive _ (eval_ne _),
    ← inf_of_nonzero v own dim a _ _ h.positive _ (eval_ne _),mapped_tables,map_zero,mapped_edges,
    hp.value (ready _ h t ht),star_cost _ t ht]

variable {Q : V → Type} [∀ x, Fintype (Q x)] (H : (∀ x,Q x) → K)

theorem W_add_inf (hv : DenseLengths v) (ha : ∀ i, 0 < a i)
    (j : ∀ x,Q x) (hj : H j ≠ 0) :
    treeInf v own a (physicalProduct (funVal (0:K)) H) =
      treeInf v own a (funVal (0:K)) + treeInf v own a H := by
  obtain ⟨r,h⟩ := exists_fit a ha
  obtain ⟨t,ht⟩ := realize v hv h.pos
  have hp := normalized (norm v) h t ht
  have he : Prepared (norm v) own dim a (mapTables (emb v) own dim (tables (0:K)))
      (mapBonds (emb v) dim (edges K)) (steps t)
      (tables (0:(norm v).valuationSubring)) (ratio t) (prob h) := by
    rw [mapped_tables,map_zero,mapped_edges]; exact hp
  rw [← value (0:K)]
  exact tree.oblique_left v own dim a _ _ (cuts _) hv he (ready _ h t ht)
    (oblique _) _ (eval_ne _) H _ hj

variable (u : L → ℝ) (l : ℝ) (hu : ∀ i, 0 < u i) (hl : 0 < l)

theorem W_price (hv : DenseLengths v) (h : Fit (fun i => l / u i) r) :
    treePrice v own (funVal (0:K)) u l = ↑(l * objective (fun i => l / u i) r) := by
  rw [treePrice_nonzero _ _ _ _ _ (fun h => nz _ (congrFun h (plane 1))),W_inf v h hv]

include hu hl in
theorem W_add (hv : DenseLengths v) :
    treePrice v own (physicalProduct (funVal (0:K)) H) u l =
      treePrice v own (funVal (0:K)) u l + treePrice v own H u l := by
  by_cases hg : H = 0
  · subst H
    have hu : physicalProduct (funVal (0:K)) (0 : (∀ x,Q x) → K) = 0 := by
      ext; simp [physicalProduct]
    simp [hu,treePrice_zero]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hg
  have hh : physicalProduct (funVal (0:K)) H ≠ 0 := fun he =>
    mul_ne_zero (nz _) hj (congrFun he (fun x => (plane 1 x,j x)))
  rw [treePrice_nonzero _ _ _ _ _ hh,
    treePrice_nonzero _ _ _ _ _ (fun h => nz _ (congrFun h (plane 1))),
    treePrice_nonzero _ _ _ _ _ hg,← WithBot.coe_add,← mul_add,
    W_add_inf v H hv (fun i => div_pos hl (hu i)) j hj]

#print axioms W_inf
#print axioms W_price
#print axioms W_add
end
end SmithGauge.InseparableStar.Root
