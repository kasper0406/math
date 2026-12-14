import SmithFullCuts

/-! The mixed residue criterion for the infima over all finite
intermediate fields of an algebraic extension. The pivot minors
and the two nonzero entries can be witnessed over the base field. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open Ultra

variable {L : Type} [Field L]

omit [DecidableEq V] [∀ x, Fintype (Q x)] in
theorem FullCuts.map (h : FullCuts owner r T M) (φ : K →+* L) :
    FullCuts owner r (mapTables φ owner r T) (mapBonds φ r M) := by
  intro e
  obtain ⟨side,hs,a,b,hdet⟩ := h e
  refine ⟨side,hs,a,b,?_⟩
  let D := Matrix.of fun i j => evaluate owner r T M (splice side (a i) (b j))
  have he : (Matrix.of fun i j => evaluate owner r (mapTables φ owner r T) (mapBonds φ r M)
      (splice side (a i) (b j))) = φ.mapMatrix D := by
    ext i j
    exact map_evaluate owner r T M φ _
  rw [he,← RingHom.map_det,map_ne_zero_iff _ φ.injective]
  exact hdet

variable [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation L ℝ≥0)

def stages :=
  ⨅ F : FiniteStage K L, sInf (Set.range (stageCost w owner r p T M F.val))

variable (s : E → ℕ) {P : V → Type} [∀ x, Fintype (P x)]
    (S : Tables K owner s P) (N : Bonds K s)

theorem FullCuts.stages_iff (h : FullCuts owner r T M) (k : FullCuts owner s S N)
    (hp : ∀ e, 0 < p e) (hr : ∀ e, 0 < r e) (hs : ∀ e, 0 < s e)
    (i : ∀ x, Q x) (j : ∀ x, P x)
    (hi : evaluate owner r T M i ≠ 0) (hj : evaluate owner s S N j ≠ 0) (hw : DenseLengths w) :
    let ψ := (emb w).comp (algebraMap K L)
    ∃ G H X Y d f a b,
      Prepared (norm w) owner r p (mapTables ψ owner r T) (mapBonds ψ r M) G X d a ∧
      Prepared (norm w) owner s p (mapTables ψ owner s S) (mapBonds ψ s N) H Y f b ∧
      Certified (norm w) owner r p X d a ∧ Certified (norm w) owner s p Y f b ∧
      (stages owner (r*s) p (joinTables owner r s T S) (joinBonds r s M N) w =
        stages owner r p T M w + stages owner s p S N w ↔ ProductTest (norm w) X Y a b) := by
  let φ := algebraMap K L
  have ht := (evaluate_join owner r s T S M N i j).trans_ne (mul_ne_zero hi hj)
  have he : mapTables φ owner (r*s) (joinTables owner r s T S) =
      joinTables owner r s (mapTables φ owner r T) (mapTables φ owner s S) := by
    funext x k
    exact map_mul φ _ _
  have hf : mapBonds φ (r*s) (joinBonds r s M N) =
      joinBonds r s (mapBonds φ r M) (mapBonds φ s N) := by
    funext e
    ext k l
    exact map_mul φ _ _
  unfold stages
  rw [← orbitInf_stages owner (r*s) p _ _ w hp _ ht,
    ← orbitInf_stages owner r p T M w hp i hi, ← orbitInf_stages owner s p S N w hp j hj,he,hf]
  apply FullCuts.add_iff w owner r p _ _ s _ _ (FullCuts.map owner r T M h φ)
    (FullCuts.map owner s S N k φ) hp hr hs i j _ _ hw
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ φ.injective).mpr hi
  · rw [map_evaluate]
    exact (map_ne_zero_iff _ φ.injective).mpr hj

end
end SmithGauge
