import SmithDescentRegular

/-! Regularized powers, products and powers of products.
All mixed internal bases remain admissible. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open Filter Topology
variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (p : E → ℝ)
    {Q P : V → Type} [∀ x,Fintype (Q x)] [∀ x,Fintype (P x)]
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)
    (F : (∀ x,Q x) → K) (H : (∀ x,P x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0) (j : ∀ x,P x) (hj : H j ≠ 0)

include h hp hi in
theorem relabel (e : ∀ x, P x ≃ Q x) :
    treeInf v owner p (fun y : ∀ x, P x => F (fun x => e x (y x))) =
      treeInf v owner p F := by
  have he := h.relabel v owner F e (fun x => (p x)⁻¹) 1
    (fun x => inv_pos.mpr (hp x)) one_pos
  have hn : F ≠ 0 := fun h => hi (congrFun h i)
  have hz : (fun y : ∀ x, P x => F (fun x => e x (y x))) ≠ 0 := by
    intro hz
    have hu := congrFun hz (fun x => (e x).symm (i x))
    exact hi (by simpa using hu)
  rw [treePrice_nonzero _ _ _ _ _ hz,treePrice_nonzero _ _ _ _ _ hn,
    WithBot.coe_eq_coe] at he
  simpa only [one_div,inv_inv,one_mul] using he

include h hp hi hj in
theorem pair_power (n : ℕ) :
    treeInf v owner p (tensorPower (physicalProduct F H) n) =
      treeInf v owner p (physicalProduct (tensorPower F n) (tensorPower H n)) := by
  let e (x : V) := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Q x) (fun _ => P x)
  refine Eq.trans ?_ (relabel v owner p h hp _ (fun x => (fun _ => i x,fun _ => j x))
    (mul_ne_zero (nonzero F i hi n) (nonzero H j hj n)) e)
  apply congrArg (treeInf v owner p)
  funext y
  simp only [tensorPower,physicalProduct,prod_mul_distrib]
  rfl

include h hp hi hj in
theorem product_le :
    regularized v owner p (physicalProduct F H) ≤
      regularized v owner p F + regularized v owner p H := by
  apply le_of_tendsto_of_tendsto'
    (limit v owner p (physicalProduct F H) h hp (fun x => (i x,j x)) (mul_ne_zero hi hj))
    ((limit v owner p F h hp i hi).add (limit v owner p H h hp j hj))
  intro n
  rw [pair_power v owner p h hp F H i hi j hj n,← add_div]
  exact div_le_div_of_nonneg_right
    (h.product_le v owner p _ _ hp _ _ (nonzero F i hi n) (nonzero H j hj n)) (by positivity)

include h hp hi in
theorem powers (m n : ℕ) :
    treeInf v owner p (tensorPower (tensorPower F m) n) =
      treeInf v owner p (tensorPower F (n*m)) := by
  let e (x : V) : (Fin (n*m) → Q x) ≃ (Fin n → Fin m → Q x) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  symm
  refine Eq.trans ?_ (relabel v owner p h hp _ _ (nonzero _ _ (nonzero F i hi m) n) e)
  apply congrArg (treeInf v owner p)
  funext y
  unfold tensorPower
  rw [← Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type]
  rfl

include h hp hi in
theorem homogeneous (m : ℕ) (hm : 0 < m) :
    regularized v owner p (tensorPower F m) = m * regularized v owner p F := by
  have ht : Tendsto (fun n : ℕ => n*m) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hm) tendsto_id
  apply tendsto_nhds_unique (limit v owner p _ h hp _ (nonzero F i hi m))
  apply Tendsto.congr' _ (((limit v owner p F h hp i hi).comp ht).const_mul (m:ℝ))
  filter_upwards with n
  simp only [Function.comp_apply,powers v owner p h hp F i hi,Nat.cast_mul]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div,mul_div_cancel₀ _ hm']

#print axioms product_le
#print axioms homogeneous
end
end SmithGauge.Descent
