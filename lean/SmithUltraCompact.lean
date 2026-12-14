import SmithUltraOrbit
import SmithUltraScale
import SmithUltraClosed

/-! Compactness modulo scalar moves, with no hypothesis of an attained
minimum over the ground field. If its log value group is dense, every
real log length exists over the ultralimit. -/
namespace SmithGauge.Ultra
open Filter Topology
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

theorem all_lengths (hd : DenseLengths v) : AllLengths (norm v) := by
  intro s
  obtain ⟨u,_,hu,ht⟩ := Dense.exists_seq_strictMono_tendsto
    (s := Set.range (fun a : Kˣ => Real.log (v (a : K)))) hd s
  choose x hx using fun n => (hu n).2
  have he (n) : (v (x n : K) : ℝ) = Real.exp (u n) := by
    rw [← hx n,Real.exp_log (NNReal.coe_pos.mpr (v.pos_iff.mpr (x n).ne_zero))]
  let y : Seq v := ⟨fun n => (x n : K),⟨Real.exp s,(Real.exp_pos _).le⟩,fun n =>
    NNReal.coe_le_coe.mp ((he n).le.trans (Real.exp_le_exp.mpr (hu n).1.le))⟩
  have hl : (norm v (proj v y) : ℝ) = Real.exp s := by
    apply tendsto_nhds_unique (NNReal.tendsto_coe.mpr (tends v y))
    exact (((Real.continuous_exp.tendsto s).comp ht).mono_left refines).congr' (Eventually.of_forall fun n => (he n).symm)
  have hn : proj v y ≠ 0 := (norm v).pos_iff.mp
    (NNReal.coe_pos.mp (hl.symm ▸ Real.exp_pos s))
  exact ⟨Units.mk0 _ hn,by change Real.log (norm v (proj v y)) = s;rw [hl,Real.log_exp]⟩

theorem dense_lengths (hd : DenseLengths v) : DenseLengths (norm v) := by
  intro s
  exact subset_closure (all_lengths v hd s)

theorem all_lengths_of_closed [IsAlgClosed K] (h : v.IsNontrivial) : AllLengths (norm v) :=
  all_lengths v (dense_of_algClosed v h)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

theorem attain_scaled (hp : ∀ e, 0 < p e) (ht : ∀ x, ∃ i, T x i ≠ 0)
    (hm : ∀ e, M e ≠ 0) (hb : BddBelow (Set.range (cost v owner r p T M)))
    (hs : ∀ R : ℝ, ∀ G : ℕ → Moves K r, (∀ n, cost v owner r p T M (G n) ≤ R) →
      ∃ c : ℕ → Half E → Kˣ, ∀ h, BoundedGauge v (fun n => scaled (c n) (G n) h)) :
    IsLeast (Set.range (extended v owner r p T M)) (orbitInf v owner r p T M) := by
  obtain ⟨u,hu,hl,hr⟩ := exists_seq_tendsto_sInf (Set.range_nonempty _) hb
  choose G hG using hr
  obtain ⟨c,hc⟩ := hs (u 0) G (fun n => (hG n).le.trans (hu (Nat.zero_le n)))
  refine attain v owner r p T M hp ht hm hb (fun n => scaled (c n) (G n)) hc ?_
  exact hl.congr' (Eventually.of_forall fun n =>
    ((scaled_cost v owner r p T M hp ht hm (c n) (G n)).trans (hG n)).symm)

#print axioms all_lengths
#print axioms dense_lengths
#print axioms all_lengths_of_closed
#print axioms attain_scaled
end
end SmithGauge.Ultra
