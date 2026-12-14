import SmithTreePrice
import SmithWordCriterion

/-! A sufficient residue-field criterion for the intrinsic tree price. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

open SmithMixed.Flag

def SparseAtEnds : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k], ∀ x, Joint.RationalSparse k (Ends owner x)

omit [Fintype V] in
theorem SparseAtEnds.detection (hs : SparseAtEnds owner) : DetectionAtEnds owner :=
  fun k _ _ x => (hs k x).detection

variable {P : V → Type} [∀ x, Fintype (P x)]
    (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K) (w : E → ℝ) (l : ℝ)

/-- No given realization, rank profile, chart, or matched sequence of powers
is needed. The remaining hypothesis is local and concerns one tensor family
at a time over algebraically closed fields. -/
theorem TreeIncidence.price_of_sparse [IsAlgClosed K] (h : TreeIncidence owner)
    (hs : SparseAtEnds owner) (hv : v.IsNontrivial)
    (hw : ∀ e, 0 < w e) (hl : 0 < l) :
    treePrice v owner (physicalProduct F H) w l =
      treePrice v owner F w l + treePrice v owner H w l :=
  h.price_eq v owner F w l H (hs.detection owner) hv hw hl

end
end SmithGauge
