import SmithReductionAlmost

/-! A nonzero ultralimit entry survives with an eventual lower bound.
This applies simultaneously to every minor of the inner pairing. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)

def Survives (C : ℝ) (x : L) := 0 < v x ∧ -C ≤ Real.log (v x)

theorem survives (x : Ultra.Seq v) :
    ∀ᶠ (n : ℕ) in U, proj v x ≠ 0 → Survives v (n : ℕ) (atN v n x) := by
  by_cases hx : proj v x = 0
  · exact Eventually.of_forall fun _ h => (h hx).elim
  have hp : 0 < Ultra.val v x := (Ultra.norm v).pos_iff.mpr hx
  have hl := (NNReal.tendsto_coe.mpr (tends v x)).log (NNReal.coe_pos.mpr hp).ne'
  let a := Real.log (Ultra.val v x) - 1
  have ha : a < Real.log (Ultra.val v x) := by unfold a; linarith
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (-a))
  filter_upwards [(tends v x).eventually (lt_mem_nhds hp),
    hl.eventually (lt_mem_nhds ha),hn.filter_mono refines] with n hn1 hn2 hn3 _
  exact ⟨hn1,(neg_le.mp hn3).trans (le_of_lt hn2)⟩

variable {m : ℕ}

def Minors (C : ℝ) (M : Sq L m) (N : Sq (Ext v) m) :=
  ∀ k : Fin (m+1), ∀ i j, compound k.val N i j ≠ 0 → Survives v C (compound k.val M i j)

theorem minors (M : Sq (Ultra.Seq v) m) :
    ∀ᶠ (n : ℕ) in U, Minors v n ((atN v n).mapMatrix M) ((proj v).mapMatrix M) := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h := survives v (compound k.val M i j)
  filter_upwards [h] with n hn
  change compound _ (M.map (proj v)) i j ≠ 0 →
    Survives v (n : ℕ) (compound _ (M.map (atN v n)) i j)
  rw [compound_map,compound_map]
  exact hn

theorem pair_survives (G H : Gauge (Ultra.Seq v) m) :
    ∀ᶠ (n : ℕ) in U, Minors v n (pair 1 (applyGauge (atN v n) G) (applyGauge (atN v n) H))
      (pair 1 (applyGauge (proj v) G) (applyGauge (proj v) H)) := by
  filter_upwards [minors v (G.invᵀ * H.inv)] with n hn
  rw [map_mul,map_mul] at hn
  rw [pair,pair,Matrix.mul_one,Matrix.mul_one]
  exact hn

#print axioms survives
#print axioms pair_survives

end
end SmithGauge.Limit
