import GrowthConditional
import GrowthRecordInfo

/-! The two reference distributions are read directly from the
coefficient matrices. Zero factors have zero growth. -/
namespace GrowthConditional
open Matrix GrowthExact GrowthAlignment GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
variable (A B C : τ → Matrix ι ι ℂ)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def rowLaw (t : τ) (i : ι) := leftMass A i t / ‖A t‖^2
def colLaw (t : τ) (i : ι) := rightMass A i t / ‖A t‖^2
def edge (u : τ × ι × ι) :=
  g u.1 * (‖C u.1 u.2.2 u.2.1‖^2 / ‖C u.1‖^2)
def first (u : τ × ι) := g u.1 * rowLaw A u.1 u.2
def last (u : τ × ι) := g u.1 * colLaw C u.1 u.2
def corners := GrowthRecord.product (rowLaw A) (colLaw B) g

omit [Fintype τ] in
theorem sizes (t : τ) : (∀ i, 0 ≤ rowLaw A t i) ∧ (∀ i, 0 ≤ colLaw A t i) ∧
    (∑ i, rowLaw A t i) ≤ 1 ∧ (∑ i, colLaw A t i) ≤ 1 := by
  refine ⟨fun i => by unfold rowLaw leftMass; positivity,
    fun i => by unfold colLaw rightMass; positivity,?_⟩
  simp only [rowLaw,colLaw,← sum_div,rows,cols]
  by_cases h : ‖A t‖=0
  · simp [h]
  simp [div_self (pow_ne_zero 2 h)]

omit [Fintype τ] in
theorem totals (t : τ) :
    (∑ i, first A B C (t,i)) = g t ∧ (∑ i, last A B C (t,i)) = g t ∧
    (∑ u, corners A B C (t,u)) = g t ∧ (∑ u, edge A B C (t,u)) = g t := by
  have ha : ∑ i, ∑ k, ‖C t k i‖^2 = ‖C t‖^2 := cols C t
  simp only [first,last,corners,GrowthRecord.product,edge,Fintype.sum_prod_type,
    ← Finset.mul_sum,← Finset.sum_mul,rowLaw,colLaw,← sum_div,rows,cols,ha]
  by_cases hx : ‖A t‖=0
  · simp [growth,hx]
  by_cases hy : ‖B t‖=0
  · simp [growth,hy]
  by_cases hz : ‖C t‖=0
  · simp [growth,hz]
  simp [div_self (pow_ne_zero 2 hx),div_self (pow_ne_zero 2 hy),div_self (pow_ne_zero 2 hz)]

omit [Fintype τ] in
theorem prices (t : τ) (i : ι) (u : ι × ι) :
    (‖oneX A C i t‖ * ‖oneY B t‖)^2 = first A B C (t,i) * last A B C (t,i) ∧
    (‖twoX A u t‖ * ‖twoY B C u t‖)^2 = corners A B C (t,u) * edge A B C (t,u) := by
  obtain ⟨h1,h2,h3,h4⟩ := lengths A B C i u t
  rw [mul_pow,mul_pow,h1,h2,h3,h4]
  simp only [first,last,corners,GrowthRecord.product,edge,growth,rowLaw,colLaw]
  by_cases hx : A t=0
  · simp [hx,leftMass]
  by_cases hy : B t=0
  · simp [hy,rightMass]
  by_cases hz : C t=0
  · simp [hz,rightMass]
  have ha := norm_ne_zero_iff.mpr hx
  have hb := norm_ne_zero_iff.mpr hy
  have hc := norm_ne_zero_iff.mpr hz
  constructor <;> field_simp

#print axioms sizes
#print axioms totals
#print axioms prices
end
end GrowthConditional
