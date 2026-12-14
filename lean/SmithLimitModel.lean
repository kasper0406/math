import SmithLimitSurvival

/-! Uniform approximation of the supports of a bounded set of changes
by supports in a fixed valued extension. No local compactness is needed. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] {s : I → ℕ}

theorem site_survives (A : ∀ i, Gauge (Ultra.Seq v) (s i)) (T : Slot P s → L) :
    ∀ᶠ (n : ℕ) in U, ∀ x, act (fun i => applyGauge (proj v) (A i)) (emb v ∘ T) x ≠ 0 →
      Survives v n (act (fun i => applyGauge (atN v n) (A i)) T x) := by
  refine eventually_all.mpr fun x => ?_
  have h := survives v (seqAct v A T x)
  filter_upwards [h] with n hn
  change (proj v ∘ seqAct v A T) x ≠ 0 →
    Survives v n ((atN v n ∘ seqAct v A T) x) at hn
  rw [eval_act,eval_act] at hn
  exact hn

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (T : Tables L owner r Q)

def Controls (C : ℝ) (Y : Moves v.valuationSubring r) (Z : Moves (Ext v) r) :=
  (∀ i u, move owner r (mapTables (emb v) owner r T) Z i u ≠ 0 →
    Survives v C (move owner r T (fun h => iso v (Y h)) i u)) ∧
  (∀ e, Minors v C (pair 1 (iso v (Y (e,false))) (iso v (Y (e,true))))
    (pair 1 (Z (e,false)) (Z (e,true))))

theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Moves v.valuationSubring r, ∃ Z, Controls v owner r T C Y Z := by
  by_contra hn
  have hb (n : ℕ) : ∃ Y : Moves v.valuationSubring r, ∀ Z, ¬Controls v owner r T n Y Z := by
    by_contra! h
    exact hn ⟨n,Nat.cast_nonneg _,h⟩
  choose Y hy using hb
  have hG (h : Half E) : BoundedGauge v (fun n => iso v (Y n h)) := by
    exact ⟨fun i j => ⟨1,fun n => ((Y n h).val i j).property⟩,
      fun i j => ⟨1,fun n => ((Y n h).inv i j).property⟩⟩
  choose A ha using fun h => assemble v _ (hG h)
  let Z := evalMoves v (proj v) r A
  have hu : ∀ᶠ (n : ℕ) in U, Controls v owner r T n (Y n) Z := by
    apply Eventually.and
    · refine eventually_all.mpr fun i => ?_
      filter_upwards [site_survives v (fun h : Ends owner i => A h.val) (T i)] with n hn
      simp only [ha] at hn
      exact hn
    · refine eventually_all.mpr fun e => ?_
      filter_upwards [pair_survives v (A (e,false)) (A (e,true))] with n hn
      rw [ha (e,false) n,ha (e,true) n] at hn
      exact hn
  obtain ⟨n,hs⟩ := hu.exists
  exact hy n Z hs

#print axioms site_survives
#print axioms uniform

end
end SmithGauge.Limit
