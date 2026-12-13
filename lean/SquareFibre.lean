import SquareRate
import SquareSelection

/-! Compact square fibre. The logarithmic gap is the one for the
source X = U₃ ⊕ V₃ and target Y = D₂ ⊕ D₂ ⊕ 1. -/
namespace SquareFibre
open Set Filter Topology Real
noncomputable section

variable {K : Type*} [TopologicalSpace K]

/-- Three matching sums over a parameter space K, with an attained square.
The perimeter and squared diagonal constraints are the only metric inputs. -/
structure Family (K : Type*) [TopologicalSpace K] where
  u : K → ℝ
  v : K → ℝ
  w : K → ℝ
  cu : Continuous u
  cv : Continuous v
  cw : Continuous w
  perimeter : ∀ p, 2 ≤ u p + v p
  diagonal : ∀ p, w p ^ 2 ≤ u p ^ 2 + v p ^ 2
  witness : ∃ p, u p = 1 ∧ v p = 1 ∧ w p = √2

/-- The gap at a square. -/
def η : ℝ := SquareRate.tgt (√2) - log 6

lemma η_pos : 0 < η := sub_pos.mpr SquareRate.benchmark

namespace Family
variable (A : Family K)

def gap (p : K) : ℝ :=
  SquareRate.tgt (A.w p) - log (exp (log 3 * A.u p) + exp (log 3 * A.v p))

def locus : Set K := {p | A.u p = 1 ∧ A.v p = 1 ∧ A.w p = √2}

lemma continuous_gap : Continuous A.gap := by
  unfold gap SquareRate.tgt
  apply Continuous.sub
  · apply Continuous.log
    · exact continuous_const.add (continuous_const.mul (continuous_const.mul A.cw).rexp)
    · intro p
      positivity
  · apply Continuous.log
    · exact (continuous_const.mul A.cu).rexp.add (continuous_const.mul A.cv).rexp
    · intro p
      positivity

lemma gap_le (p : K) : A.gap p ≤ η :=
  (SquareRate.matchingRates (A.perimeter p) (A.diagonal p)).2.2.1

lemma gap_eq (p : K) : A.gap p = η ↔ p ∈ A.locus :=
  (SquareRate.matchingRates (A.perimeter p) (A.diagonal p)).2.2.2

lemma peak : ∃ p, A.gap p = η := by
  obtain ⟨p,hp⟩ := A.witness
  exact ⟨p, (A.gap_eq p).mpr hp⟩

variable [CompactSpace K]

/-- Both limits for the actual logarithmic gap, with the two extreme
values attained at parameters with the specified three matching sums. -/
theorem reconstruction {h : K → ℝ} (hh : Continuous h) :
    ∃ a ∈ A.locus, ∃ b ∈ A.locus,
      (∀ p ∈ A.locus, h a ≤ h p ∧ h p ≤ h b) ∧
      Tendsto (SquareSelection.lower A.gap h η) atTop (𝓝 (h a)) ∧
      Tendsto (SquareSelection.upper A.gap h η) atTop (𝓝 (h b)) := by
  have hc : IsCompact {p | A.gap p = η} :=
    (isClosed_eq A.continuous_gap continuous_const).isCompact
  obtain ⟨a,ha,h₁⟩ := hc.exists_isMinOn A.peak hh.continuousOn
  obtain ⟨b,hb,h₂⟩ := hc.exists_isMaxOn A.peak hh.continuousOn
  refine ⟨a, (A.gap_eq a).mp ha, b, (A.gap_eq b).mp hb, ?_,
    SquareSelection.lowerLimit A.continuous_gap hh η_pos A.gap_le ha h₁,
    SquareSelection.upperLimit A.continuous_gap hh η_pos A.gap_le hb h₂⟩
  intro p hp
  have hpeak := (A.gap_eq p).mpr hp
  exact ⟨isMinOn_iff.mp h₁ p hpeak, isMaxOn_iff.mp h₂ p hpeak⟩

/-- For one test the width vanishes iff all square points agree on that test. -/
theorem widthIff {h : K → ℝ} (hh : Continuous h) :
    Tendsto (SquareSelection.width A.gap h η) atTop (𝓝 0) ↔
      ∀ p ∈ A.locus, ∀ q ∈ A.locus, h p = h q := by
  rw [SquareSelection.vanishingWidth A.continuous_gap hh η_pos A.gap_le A.peak]
  simp only [A.gap_eq]
  exact ⟨fun h p hp q hq => h p q hp hq, fun h p q hp hq => h p hp q hq⟩

/-- A jointly separating family suffices to test uniqueness. The only
existence hypothesis is a single square witness in A. -/
theorem uniqueIff {I : Type*} (H : I → K → ℝ)
    (hh : ∀ i, Continuous (H i))
    (sep : ∀ p q, (∀ i, H i p = H i q) → p = q) :
    (∃! p, A.u p = 1 ∧ A.v p = 1 ∧ A.w p = √2) ↔
      ∀ i, Tendsto (SquareSelection.width A.gap (H i) η) atTop (𝓝 0) := by
  rw [← SquareSelection.uniqueIff H A.continuous_gap hh η_pos A.gap_le A.peak sep]
  simp only [A.gap_eq]
  rfl

#print axioms reconstruction
#print axioms widthIff
#print axioms uniqueIff
end Family
end
end SquareFibre
