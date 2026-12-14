import SmithUltraCompact
import SmithPreparedProduct

/-! Transfer of the product criterion from attained minima on the
ultralimit field to infima of the original fixed network orbits. -/
namespace SmithGauge.Ultra
open Matrix
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r s : E → ℕ) (p : E → ℝ)
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    (T : Tables K owner r P) (S : Tables K owner s Q) (M : Bonds K r) (N : Bonds K s)

theorem inf_of_nonzero (hp : ∀ e, 0 < p e) (i : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) :
    orbitInf (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) =
      orbitInf v owner r p T M := by
  obtain ⟨ht,hm⟩ := nonzero_data owner r T M i hi
  exact inf_eq_of_contraction v owner r p T M hp ht hm i hi

theorem optimal_certified (hv : DenseLengths v)
    (hne : ∀ e, owner (e,false) ≠ owner (e,true)) (hp : ∀ e, 0 < p e)
    (hr : ∀ e, 0 < r e) (hm : ∀ e, (M e).det ≠ 0)
    (i : ∀ x, P x) (hi : evaluate owner r T M i ≠ 0)
    (hT : IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M)) :
    ∃ G X d a,
      Prepared (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) G X d a ∧
      Certified (norm v) owner r p X d a ∧
      ∀ L, extended v owner r p T M G ≤ extended v owner r p T M L := by
  obtain ⟨G,hG⟩ := hT.1
  have hg (L) : extended v owner r p T M G ≤ extended v owner r p T M L :=
    hG.le.trans (hT.2 (Set.mem_range_self L))
  have he : evaluate owner r (mapTables (emb v) owner r T) (mapBonds (emb v) r M) i ≠ 0 := by
    rw [map_evaluate]
    exact (map_ne_zero_iff _ (emb v).injective).mpr hi
  have hd (e) : (mapBonds (emb v) r M e).det ≠ 0 := by
    change ((emb v).mapMatrix (M e)).det ≠ 0
    rw [← RingHom.map_det,map_ne_zero_iff _ (emb v).injective]
    exact hm e
  obtain ⟨X,d,a,hx⟩ := prepared_exists (norm v) owner r p _ _
    (nonzero_data owner r _ _ i he).1 hd hr G
  exact ⟨G,X,d,a,hx,(hx.iff (dense_lengths v hv) hne hp).mpr hg,hg⟩

/-- Neither input needs to attain its infimum over the ground field.
Only the two separate inputs need a compactness argument. The mixed
product uses unconditional equality of the two orbit infima. -/
theorem add_iff (hv : DenseLengths v) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (hp : ∀ e, 0 < p e) (hr : ∀ e, 0 < r e) (hs : ∀ e, 0 < s e)
    (hm : ∀ e, (M e).det ≠ 0) (hn : ∀ e, (N e).det ≠ 0)
    (i : ∀ x, P x) (j : ∀ x, Q x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0)
    (hT : IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M))
    (hS : IsLeast (Set.range (extended v owner s p S N)) (orbitInf v owner s p S N)) :
    ∃ G H X Y d f a b,
      Prepared (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) G X d a ∧
      Prepared (norm v) owner s p (mapTables (emb v) owner s S) (mapBonds (emb v) s N) H Y f b ∧
      Certified (norm v) owner r p X d a ∧ Certified (norm v) owner s p Y f b ∧
      (orbitInf v owner (r*s) p (joinTables owner r s T S) (joinBonds r s M N) =
        orbitInf v owner r p T M + orbitInf v owner s p S N ↔ ProductTest (norm v) X Y a b) := by
  obtain ⟨G,X,d,a,hx,hX,hg⟩ := optimal_certified v owner r p T M hv hne hp hr hm i hi hT
  obtain ⟨H,Y,f,b,hy,hY,hh⟩ := optimal_certified v owner s p S N hv hne hp hs hn j hj hS
  refine ⟨G,H,X,Y,d,f,a,b,hx,hy,hX,hY,?_⟩
  have he : mapTables (emb v) owner (r*s) (joinTables owner r s T S) =
      joinTables owner r s (mapTables (emb v) owner r T) (mapTables (emb v) owner s S) := by
    funext x k
    exact map_mul (emb v) _ _
  have hf : mapBonds (emb v) (r*s) (joinBonds r s M N) =
      joinBonds r s (mapBonds (emb v) r M) (mapBonds (emb v) s N) := by
    funext e
    ext k l
    exact map_mul (emb v) _ _
  have hw := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  rw [← inf_of_nonzero v owner (r*s) p _ _ hp _ hw,he,hf,
    ← inf_of_nonzero v owner r p T M hp i hi,← inf_of_nonzero v owner s p S N hp j hj]
  apply hx.add_iff hy (dense_lengths v hv) hne hp i j _ _ hg hh
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ (emb v).injective).mpr hi
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ (emb v).injective).mpr hj

#print axioms inf_of_nonzero
#print axioms optimal_certified
#print axioms add_iff
end
end SmithGauge.Ultra
