import SmithDescentNodes
import SmithDescentComplete

/-! Explicit bounds for integral coordinates, including extensions
without a power basis or sufficiently many interpolation nodes. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K L V E I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0) (owner : Half E → V) (p : E → ℝ)
    {Q : V → Type} [∀ x,Fintype (Q x)]

theorem integral_bound (b : Module.Basis I K L) (ib : I) (h1 : b ib = 1)
    (hu : ∀ i, w (b i) ≤ 1) (hc : ∀ i x, v (b.coord i x) ≤ w x)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    treeInf v owner p F ≤ treeInf w owner p (fun x => algebraMap K L (F x)) +
      ∑ e, Real.log ((Fintype.card I : ℝ) ^ (Fintype.card V + Fintype.card E)) / p e := by
  let π := b.coord ib
  have hπ : π 1 = 1 := by
    unfold π
    rw [← h1,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  have ha (j : I) (x : L) : (v (b.coord j x) : ℝ) ≤ Real.exp 0 * w x := by
    rw [Real.exp_zero,one_mul]
    exact NNReal.coe_le_coe.mpr (hc _ _)
  have hc' (z : Grid I V E) : (v (weight b π V E z) : ℝ) ≤ Real.exp 0 := by
    rw [Real.exp_zero,← NNReal.coe_one]
    apply NNReal.coe_le_coe.mpr
    refine (hc ib _).trans ?_
    rw [map_mul,map_prod,map_prod]
    exact mul_le_one' (prod_le_one fun _ _ => hu _) (prod_le_one fun _ _ => hu _)
  obtain ⟨x₀⟩ := h.inhabited
  let R := ofBasis b π v w x₀ E hπ 0 0 ha hc'
  have ht := ofBasis_tax b π v w x₀ E hπ 0 0 ha hc' p
  apply (R.bound owner p h hp F i hi).trans_eq
  exact congrArg (_ + ·) (by simpa [R,Grid,pow_add] using ht)

theorem integral_price (b : Module.Basis I K L) (ib : I) (h1 : b ib = 1)
    (hu : ∀ i, w (b i) ≤ 1) (hc : ∀ i x, v (b.coord i x) ≤ w x)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e) (l : ℝ) (hl : 0 < l)
    (F : (∀ x,Q x) → K) :
    treePrice v owner F p l ≤ treePrice w owner (fun x => algebraMap K L (F x)) p l +
      ↑((∑ e, p e) * Real.log ((Fintype.card I : ℝ) ^ (Fintype.card V + Fintype.card E))) := by
  by_cases hn : F = 0
  · rw [hn,treePrice_zero]
    exact bot_le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hn' : (fun x => algebraMap K L (F x)) ≠ 0 := fun h =>
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi (congrFun h i)
  rw [treePrice_nonzero _ _ _ _ _ hn,treePrice_nonzero _ _ _ _ _ hn',
    ← WithBot.coe_add,WithBot.coe_le_coe]
  have hle := integral_bound v w owner (fun e => l / p e) b ib h1 hu hc h
    (fun e => div_pos hl (hp e)) F i hi
  apply (mul_le_mul_of_nonneg_left hle hl.le).trans_eq
  rw [mul_add,mul_sum,sum_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  have he := hp e
  field_simp

#print axioms integral_bound
#print axioms integral_price
end
end SmithGauge.Descent
