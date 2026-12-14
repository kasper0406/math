import SmithInsideNetwork

/-! Intrinsic additivity and exact regularization for profiles including the rank-two interior cases. -/
namespace SmithGauge
open Matrix Finset Ultra Descent
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)
    {P : V → Type} [∀ x, Fintype (P x)]
    {X : Tables (norm v).valuationSubring owner r Q}
    {d : ∀ e, Fin (r e) → Ext v} {a : ∀ e, Price.Law (Fin (r e))} {G : Moves (Ext v) r}

theorem TreeIncidence.inside_left [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : InsideProfile (norm v) owner r X a)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    (H : (∀ x, P x) → K) (j : ∀ x, P x) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct (evaluate owner r T M) H) =
      treeInf v owner p (evaluate owner r T M) + treeInf v owner p H := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.test_left v owner r p T M ht hv hp hc (fun hd => inside_test _ hc hd ho) i hi H j hj

#print axioms TreeIncidence.inside_left

theorem TreeIncidence.inside_regular [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : InsideProfile (norm v) owner r X a)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    : regularized v owner p (evaluate owner r T M) = treeInf v owner p (evaluate owner r T M) := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.test_regular v owner r p T M ht hv hp hc (fun hd => inside_test _ hc hd ho) i hi

#print axioms TreeIncidence.inside_regular
end
end SmithGauge
