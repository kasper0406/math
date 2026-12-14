import SmithInsideFlow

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

theorem TreeIncidence.inside_pair [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hu : FullCuts owner s S N) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hq : Prepared (norm v) owner s p (mapTables (emb v) owner s S)
      (mapBonds (emb v) s N) H Y f b)
    (hc : Certified (norm v) owner r p X d a) (hd : Certified (norm v) owner s p Y f b)
    (ho : ProductTest (norm v) X Y a b)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    (j : ∀ x, P x) (hj : evaluate owner s S N j ≠ 0) :
    treeInf v owner p (physicalProduct (evaluate owner r T M) (evaluate owner s S N)) =
      treeInf v owner p (evaluate owner r T M) + treeInf v owner p (evaluate owner s S N) := by
  have ha := hc.positive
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
    ((hp.iff (dense_lengths v hv) hne ha).mp hc) ((hq.iff (dense_lengths v hv) hne ha).mp hd)).mpr ho
  · rw [map_evaluate]; exact (map_ne_zero_iff _ (emb v).injective).mpr hi
  rw [map_evaluate]; exact (map_ne_zero_iff _ (emb v).injective).mpr hj

#print axioms TreeIncidence.inside_pair
end
end SmithGauge
