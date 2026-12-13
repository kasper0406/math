import SmithChart
import SmithReductionSpectrum

/-! The two endpoints of a minor path agree with the Smith power sums
of genuine matrices whenever the log scalings are realized in the field. -/
namespace SmithEndpoints
open SmithEdge SmithCompound SmithVariation SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem initial (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (p : ℝ) (a b : Fin n → ℝ) :
    edge n p (path v M a b) 0 = Real.log (power v p M) / p := by
  obtain ⟨d,A,B,hd,hs,hA,hB,hM⟩ := SmithReductionSort.exists_sorted v M hm
  rw [power_eq v p M d A B hA hB hM, hM, edge, Finset.sum_range]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have he := (valid v d hd hs A B hA hB a b).2.2 i.val i.isLt
  unfold present at he
  rw [he, logs, dite_eq_left i.isLt, Real.rpow_def_of_pos
    (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd i))),mul_comm]

def delta (a : Fin n → K) (i : Fin n) : ℝ := Real.log (v (a i))

/-- This comparison is an equality of sets of nonzero-minor log magnitudes.
All zero minors remain zero under invertible diagonal changes. -/
theorem rescale (M : Matrix (Fin n) (Fin n) K)
    (a b : Fin n → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (k : ℕ) :
    path v M (delta v a) (delta v b) k 1 =
    path v (Matrix.diagonal a * M * Matrix.diagonal b) 0 0 k 0 := by
  unfold path
  split
  · rfl
  · rw [compound_mul, compound_mul, compound_diagonal, compound_diagonal]
    unfold logMax
    apply congrArg sSup
    ext z
    simp only [Set.mem_ofPred_eq, Matrix.mul_diagonal, Matrix.diagonal_mul,
      zero_mul, one_mul, add_zero]
    apply exists_congr
    intro i
    apply exists_congr
    intro j
    have hu := SmithReduction.prodPos v a ha i.val
    have hv := SmithReduction.prodPos v b hb j.val
    rw [map_mul, map_mul, mul_pos_iff_of_pos_right hv, mul_pos_iff_of_pos_left hu]
    refine and_congr_right fun h => ?_
    have ht := (NNReal.coe_pos.mpr h).ne'
    have h₁ := (NNReal.coe_pos.mpr hu).ne'
    have h₂ := (NNReal.coe_pos.mpr hv).ne'
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.log_mul (mul_ne_zero h₁ ht) h₂,
        Real.log_mul h₁ ht, SmithReduction.logProd v a ha, SmithReduction.logProd v b hb]
    simp only [delta,add_assoc,add_comm]

theorem finalValue (M : Matrix (Fin n) (Fin n) K) (hm : M.det ≠ 0)
    (p : ℝ) (a b : Fin n → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    edge n p (path v M (delta v a) (delta v b)) 1 =
      Real.log (power v p (Matrix.diagonal a * M * Matrix.diagonal b)) / p := by
  have hn : (Matrix.diagonal a * M * Matrix.diagonal b).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)) hm)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))
  rw [← initial v _ hn p 0 0]
  simp only [edge,inc,rescale v M a b ha hb]

#print axioms initial
#print axioms rescale
#print axioms finalValue
end
end SmithEndpoints
