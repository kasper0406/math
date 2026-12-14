import SmithResidueEdge

/-! No change at a single vertex decreases its incident cost. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K L P : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype P]
    {r : L → ℕ} (v : Valuation K ℝ≥0)

def LocalMin (T : Slot P r → v.valuationSubring) (a : L → ℝ)
    (d : ∀ l, Fin (r l) → K) : Prop :=
  ∀ G : ∀ l, Gauge K (r l), (∑ l, logCost v (a l) (diagonal (d l))) ≤
    vertex v (act G (castTable v T)) +
    ∑ l, logCost v (a l) (diagonal (d l) * (G l).inv)

end
end SmithGauge
