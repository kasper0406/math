import SmithDescentBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! No orthogonality or separability is needed over a complete base.
The linear projection onto the base exists even when field trace vanishes. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

theorem finite_bound {I : Type} [Fintype I] (f : I → ℝ) :
    ∃ a : ℝ, ∀ i, f i ≤ Real.exp a := by
  let a := ∑ i, |f i|
  refine ⟨a,fun i => (le_abs_self _).trans ?_⟩
  have he : |f i| ≤ a := single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a))

theorem projection {K L I : Type} [Field K] [Field L] [Algebra K L] (b : Module.Basis I K L) :
    ∃ π : L →ₗ[K] K, π 1 = 1 := by
  have hn : ¬ ∀ i, b.coord i 1 = 0 := fun h => one_ne_zero (b.forall_coord_eq_zero_iff.mp h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨(b.coord i 1)⁻¹ • b.coord i, by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hi]⟩

theorem bounded {K L I V E : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
    [Nonempty V] [Fintype V] [Fintype E]
    (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (b : Module.Basis I K L) (a : ℝ)
    (ha : ∀ i x, (v (b.coord i x) : ℝ) ≤ Real.exp a * w x) :
    Nonempty (Recipe v w (algebraMap K L) V E) := by
  classical
  obtain ⟨π,hπ⟩ := projection b
  obtain ⟨c,hc⟩ := finite_bound (fun z => (v (weight b π V E z) : ℝ))
  exact ⟨ofBasis b π v w (Classical.arbitrary V) E hπ a c ha hc⟩

theorem complete {K L V E : Type} [NontriviallyNormedField K] [NormedField L]
    [NormedAlgebra K L] [FiniteDimensional K L] [CompleteSpace K]
    [Nonempty V] [Fintype V] [Fintype E] (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0)
    (hv : ∀ x, (v x : ℝ) = ‖x‖) (hw : ∀ x, (w x : ℝ) = ‖x‖) :
    Nonempty (Recipe v w (algebraMap K L) V E) := by
  let b := Module.finBasis K L
  let f (i) : L →L[K] K :=
    ⟨b.coord i,LinearMap.continuous_of_finiteDimensional _⟩
  obtain ⟨a,ha⟩ := finite_bound fun i => ‖f i‖
  refine bounded v w b a ?_
  intro i x
  rw [hv,hw]
  exact ((f i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))

#print axioms bounded
#print axioms complete
end
end SmithGauge.Descent
