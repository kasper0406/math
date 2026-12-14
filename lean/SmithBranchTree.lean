import SmithBranchNetwork
import SmithTreeProduct

/-! A certified binary profile adds against arbitrary physical tensors. -/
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

/-- A mixed test against every prepared partner suffices. -/
theorem TreeIncidence.test_left [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : ∀ {s : E → ℕ} {R : V → Type} [∀ x, Fintype (R x)]
        {Y : Tables (norm v).valuationSubring owner s R}
        {f : ∀ e, Fin (s e) → Ext v} {b : ∀ e, Price.Law (Fin (s e))},
      Certified (norm v) owner s p Y f b → ProductTest (norm v) X Y a b)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    (H : (∀ x, P x) → K) (j : ∀ x, P x) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct (evaluate owner r T M) H) =
      treeInf v owner p (evaluate owner r T M) + treeInf v owner p H := by
  obtain ⟨s,S,N,he,hu⟩ := h.minimal v owner H j hj
  subst H
  have ha := hc.positive
  obtain ⟨_,_,_,_,hq,hd,hn⟩ := FullCuts.optimal v owner s p S N hu ha
    (widths_pos owner s S N j hj) j hj hv
  have hh := TreeIncidence.common owner r T M s S N h ht hu
  have hg := (CommonCuts.full owner r T M s S N hh).2.2
  have hz := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [← evaluate_physical owner r T M s S N]
  unfold treeInf
  rw [FullCuts.all_inf v owner (r*s) p _ _ hg ha _ hz,
    FullCuts.all_inf v owner r p _ _ ht ha i hi,FullCuts.all_inf v owner s p _ _ hu ha j hj,
    ← inf_of_nonzero v owner (r*s) p _ _ ha _ hz,← inf_of_nonzero v owner r p _ _ ha i hi,
    ← inf_of_nonzero v owner s p _ _ ha j hj]
  have h₁ : mapTables (emb v) owner (r*s) (joinTables owner r s T S) =
      joinTables owner r s (mapTables (emb v) owner r T) (mapTables (emb v) owner s S) := by
    funext x k
    exact map_mul (emb v) _ _
  have h₂ : mapBonds (emb v) (r*s) (joinBonds r s M N) =
      joinBonds r s (mapBonds (emb v) r M) (mapBonds (emb v) s N) := by
    funext e
    ext k l
    exact map_mul (emb v) _ _
  rw [h₁,h₂]
  have hne := FullCuts.distinct owner r T M ht
  refine (hp.add_iff hq (dense_lengths v hv) hne ha i j ?_ ?_
    ((hp.iff (dense_lengths v hv) hne ha).mp hc) hn).mpr (ho hd)
  · rw [map_evaluate]; exact (map_ne_zero_iff _ (emb v).injective).mpr hi
  rw [map_evaluate]; exact (map_ne_zero_iff _ (emb v).injective).mpr hj

#print axioms TreeIncidence.test_left

theorem TreeIncidence.binary_left [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : BinaryProfile owner r a)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    (H : (∀ x, P x) → K) (j : ∀ x, P x) (hj : H j ≠ 0) :
    treeInf v owner p (physicalProduct (evaluate owner r T M) H) =
      treeInf v owner p (evaluate owner r T M) + treeInf v owner p H := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.test_left v owner r p T M ht hv hp hc (fun hd => binary_test _ hc hd ho) i hi H j hj

#print axioms TreeIncidence.binary_left
end
end SmithGauge
