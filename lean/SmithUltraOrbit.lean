import SmithUltraCost

/-! No change in the closed range of the fixed network cost under the
valued ultralimit extension. Bounded minimizing gauges with bounded
inverses give an actual minimizer there. -/
namespace SmithGauge.Ultra
open Filter Topology Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

def extended := cost (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M)

variable (hp : ∀ e, 0 < p e) (ht : ∀ x, ∃ i, T x i ≠ 0) (hm : ∀ e, M e ≠ 0)

include hp ht hm
theorem lift_limit (H : Moves (Ext v) r) :
    ∃ G : ℕ → Moves K r, (∀ h, BoundedGauge v (fun n => G n h)) ∧
      Tendsto (fun n => cost v owner r p T M (G n)) U
        (𝓝 (extended v owner r p T M H)) := by
  choose A hA using fun h => gauge_surjective v (H h)
  have he : evalMoves v (proj v) r A = H := funext hA
  refine ⟨fun n => evalMoves v (atN v n) r A,fun h => ?_,?_⟩
  · exact ⟨fun i j => ((A h).val i j).property,fun i j => ((A h).inv i j).property⟩
  · rw [← he]
    exact cost_limit v owner r p T M hp ht hm A

theorem range_closure :
    closure (Set.range (extended v owner r p T M)) =
      closure (Set.range (cost v owner r p T M)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (range_subset v (norm v) (emb v) (isometry v) owner r p T M))
  rintro _ ⟨H,rfl⟩
  obtain ⟨G,_,hG⟩ := lift_limit v owner r p T M hp ht hm H
  exact mem_closure_of_tendsto hG (Eventually.of_forall fun _ => Set.mem_range_self _)

theorem lower (b : ℝ) (hb : ∀ G, b ≤ cost v owner r p T M G)
    (H : Moves (Ext v) r) : b ≤ extended v owner r p T M H := by
  obtain ⟨G,_,hG⟩ := lift_limit v owner r p T M hp ht hm H
  exact ge_of_tendsto hG (Eventually.of_forall fun n => hb (G n))

theorem inf_eq (hb : BddBelow (Set.range (cost v owner r p T M))) :
    orbitInf (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) =
      orbitInf v owner r p T M := by
  have h : ∀ H, orbitInf v owner r p T M ≤ extended v owner r p T M H :=
    lower v owner r p T M hp ht hm _ (fun G => csInf_le hb (Set.mem_range_self G))
  have hl := Set.forall_mem_range.mpr h
  exact le_antisymm (csInf_le_csInf ⟨_,hl⟩ (Set.range_nonempty _)
    (range_subset v (norm v) (emb v) (isometry v) owner r p T M))
    (le_csInf (Set.range_nonempty _) hl)

theorem inf_eq_of_contraction (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    orbitInf (norm v) owner r p (mapTables (emb v) owner r T) (mapBonds (emb v) r M) =
      orbitInf v owner r p T M :=
  inf_eq v owner r p T M hp ht hm (cost_bddBelow v owner r p T M hp a ha)

theorem realize (G : ℕ → Moves K r) (hg : ∀ h, BoundedGauge v (fun n => G n h))
    {b : ℝ} (hb : Tendsto (fun n => cost v owner r p T M (G n)) U (𝓝 b)) :
    ∃ H, extended v owner r p T M H = b := by
  choose A hA using fun h => assemble v _ (hg h)
  have he (n : ℕ) : evalMoves v (atN v n) r A = G n := funext (fun h => hA h n)
  have hL := cost_limit v owner r p T M hp ht hm A
  simp only [he] at hL
  exact ⟨_,tendsto_nhds_unique hL hb⟩

/-- Attainment over the valued extension. No attainment over K is assumed. -/
theorem attain (hb : BddBelow (Set.range (cost v owner r p T M)))
    (G : ℕ → Moves K r) (hg : ∀ h, BoundedGauge v (fun n => G n h))
    (hG : Tendsto (fun n => cost v owner r p T M (G n)) atTop (𝓝 (orbitInf v owner r p T M))) :
    IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M) := by
  refine ⟨realize v owner r p T M hp ht hm G hg (hG.mono_left refines),?_⟩
  exact Set.forall_mem_range.mpr (lower v owner r p T M hp ht hm _
    (fun g => csInf_le hb (Set.mem_range_self g)))

#print axioms lift_limit
#print axioms range_closure
#print axioms inf_eq
#print axioms inf_eq_of_contraction
#print axioms realize
#print axioms attain
end
end SmithGauge.Ultra
