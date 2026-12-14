import SmithTreeColumns
import SmithWitnessDiagonal

/-! A single-family row-space criterion for unrestricted product gauges. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

open SmithMixed.Flag

def RowsAtEnds : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∀ x, Joint.Highest.RationalRows k (Ends owner x)

omit [Fintype V] in
theorem RowsAtEnds.sparse (hs : RowsAtEnds owner) : SparseAtEnds owner :=
  fun k _ _ x => (hs k x).sparse

variable {P : V → Type} [∀ x, Fintype (P x)]
    (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K) (w : E → ℝ) (l : ℝ)

/-- No given realization, rank profile, chart, or matched sequence of powers
is needed. The remaining hypothesis is local and concerns one tensor family
at a time over algebraically closed fields. -/
theorem TreeIncidence.price_of_rows [IsAlgClosed K] (h : TreeIncidence owner)
    (hs : RowsAtEnds owner) (hv : v.IsNontrivial)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l :=
  h.price_of_sparse v owner F H w l (hs.sparse owner) hv hw hl

#print axioms TreeIncidence.price_of_rows

end
end SmithGauge
