import SmithInsideGraphNetwork

/-! A pair of certificates can be tested using their two specific laws. -/
namespace SmithGauge
open Matrix Finset Ultra
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)
    {P : V → Type} [∀ x, Fintype (P x)]
    {X : Tables (norm v).valuationSubring owner r Q}
    {d : ∀ e, Fin (r e) → Ext v} {a : ∀ e, Price.Law (Fin (r e))} {G : Moves (Ext v) r}


variable (s : E → ℕ) (S : Tables K owner s P) (N : Bonds K s)
    {Y : Tables (norm v).valuationSubring owner s P}
    {f : ∀ e, Fin (s e) → Ext v} {b : ∀ e, Price.Law (Fin (s e))} {H : Moves (Ext v) s}

theorem TreeIncidence.inside_graph [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hu : FullCuts owner s S N) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hq : Prepared (norm v) owner s p (mapTables (emb v) owner s S)
      (mapBonds (emb v) s N) H Y f b)
    (hc : Certified (norm v) owner r p X d a) (hd : Certified (norm v) owner s p Y f b)
    (ho : GraphProfile (norm v) owner r s X a b)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    (j : ∀ x, P x) (hj : evaluate owner s S N j ≠ 0) :
    treeInf v owner p (physicalProduct (evaluate owner r T M) (evaluate owner s S N)) =
      treeInf v owner p (evaluate owner r T M) + treeInf v owner p (evaluate owner s S N) := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.inside_pair v owner r p T M s S N ht hu hv hp hq hc hd
    (graph_test _ hc hd ho) i hi j hj

#print axioms TreeIncidence.inside_graph
end
end SmithGauge
