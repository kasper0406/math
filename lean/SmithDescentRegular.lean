import SmithDescentPower

/-! Any uniform upper bound for descent gives equality of the
regularized prices. The extension need not preserve single-copy prices. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open Filter Topology
variable {K L V E : Type} [Field K] [Field L] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0} {φ : K →+* L}
    (owner : Half E → V) (p : E → ℝ) {Q : V → Type} [∀ x,Fintype (Q x)]

omit [Fintype V] [DecidableEq V] [∀ x,Fintype (Q x)] in
theorem map_power (φ : K →+* L) (F : (∀ x,Q x) → K) (n : ℕ) :
    tensorPower (fun x => φ (F x)) n = fun y => φ (tensorPower F n y) :=
  funext fun _ => (map_prod φ _ _).symm

theorem regularized_le (v : Valuation K ℝ≥0) (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    regularized v owner p F ≤ treeInf v owner p (tensorPower F n) / (n:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hb : BddBelow (Set.range fun n : ℕ =>
      treeInf v owner p (tensorPower F (n+1)) / ((n:ℝ)+1)) := by
    refine (below v owner p F h hp i hi).mono ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨j+1,by simp⟩
  exact csInf_le hb ⟨k,by simp⟩

theorem regularized_map_le (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (hφ : ∀ x,w (φ x) = v x) (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    regularized w owner p (fun x => φ (F x)) ≤ regularized v owner p F := by
  apply le_of_tendsto_of_tendsto'
    (limit w owner p (fun x => φ (F x)) h hp i ((map_ne_zero_iff _ φ.injective).mpr hi))
    (limit v owner p F h hp i hi)
  intro n
  rw [map_power]
  exact div_le_div_of_nonneg_right
    (scalar_le owner p h hp hφ _ _ (nonzero F i hi n)) (by positivity)

theorem regularized_eq (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (hφ : ∀ x,w (φ x) = v x) (F : (∀ x,Q x) → K) (i : ∀ x,Q x) (hi : F i ≠ 0)
    (C : ℝ) (hb : ∀ n : ℕ, treeInf v owner p (tensorPower F n) ≤
      treeInf w owner p (fun y => φ (tensorPower F n y)) + C) :
    regularized v owner p F = regularized w owner p (fun x => φ (F x)) := by
  refine le_antisymm ?_ (regularized_map_le owner p h hp hφ F i hi)
  have he := (limit w owner p (fun x => φ (F x)) h hp i
    ((map_ne_zero_iff _ φ.injective).mpr hi)).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at he
  apply le_of_tendsto_of_tendsto' (limit v owner p F h hp i hi) he
  intro n
  simp only [map_power,← add_div]
  exact div_le_div_of_nonneg_right (hb n) (by positivity)

theorem Recipe.regularized_eq (R : Recipe v w φ V E) (h : TreeIncidence owner)
    (hp : ∀ e, 0 < p e) (hφ : ∀ x,w (φ x) = v x) (F : (∀ x,Q x) → K) (i : ∀ x,Q x)
    (hi : F i ≠ 0) :
    regularized v owner p F = regularized w owner p (fun x => φ (F x)) :=
  Descent.regularized_eq owner p h hp hφ F i hi (R.tax p)
    fun n => R.bound owner p h hp _ _ (nonzero F i hi n)

#print axioms regularized_le
#print axioms regularized_eq
#print axioms Recipe.regularized_eq
end
end SmithGauge.Descent
