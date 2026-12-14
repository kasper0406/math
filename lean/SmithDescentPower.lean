import SmithDescentBound
import SmithRootPermute
import Mathlib.Analysis.Subadditive

/-! Fekete's lemma for the tree price over grouped physical powers.
No hypothesis about residue tensorization is used. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

open Filter Topology
variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (p : E → ℝ)
    {Q : V → Type} [∀ x,Fintype (Q x)] (F : (∀ x,Q x) → K)

def tensorPower (n : ℕ) (y : ∀ x, Fin n → Q x) := ∏ j, F (fun x => y x j)

def regularized := sInf (Set.range fun n : ℕ =>
  treeInf v owner p (tensorPower F (n+1)) / ((n:ℝ)+1))

omit [Fintype V] [DecidableEq V] [∀ x,Fintype (Q x)] in
theorem nonzero (i : ∀ x,Q x) (hi : F i ≠ 0) (m : ℕ) :
    tensorPower F m (fun x _ => i x) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hi

omit [Fintype V] [DecidableEq V] [∀ x,Fintype (Q x)] in
theorem append (m n : ℕ) :
    tensorPower F (m+n) =
      fun y => physicalProduct (tensorPower F m) (tensorPower F n)
        (fun x => (Fin.appendEquiv m n).symm (y x)) := by
  funext y
  unfold tensorPower physicalProduct
  rw [Fin.prod_univ_add]
  rfl

theorem subadd (h : TreeIncidence owner) (hp : ∀ e, 0 < p e) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    Subadditive (fun n => treeInf v owner p (tensorPower F n)) := by
  intro m n
  let G := physicalProduct (tensorPower F m) (tensorPower F n)
  have he := h.relabel v owner G (fun _ => (Fin.appendEquiv m n).symm)
    (fun e => (p e)⁻¹) 1 (fun e => inv_pos.mpr (hp e)) one_pos
  have hn : G ≠ 0 := fun h =>
    mul_ne_zero (nonzero F i hi m) (nonzero F i hi n) (congrFun h (fun x => (fun _ => i x,fun _ => i x)))
  have hz : tensorPower F (m+n) ≠ 0 := fun h =>
    nonzero F i hi _ (congrFun h (fun x _ => i x))
  unfold G at he
  rw [← append,treePrice_nonzero _ _ _ _ _ hz,treePrice_nonzero _ _ _ _ _ hn,
    WithBot.coe_eq_coe] at he
  simp only [one_div,inv_inv,one_mul] at he
  exact he.trans_le (h.product_le v owner p _ _ hp _ _ (nonzero F i hi m) (nonzero F i hi n))

theorem below (h : TreeIncidence owner) (hp : ∀ e, 0 < p e) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    BddBelow (Set.range fun n : ℕ => treeInf v owner p (tensorPower F n) / (n:ℝ)) := by
  refine ⟨min 0 (Real.log (v (F i))),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n = 0
  · simp [hn]
  have hl := h.lower v owner p _ hp _ (nonzero F i hi n)
  simp only [tensorPower,prod_const,card_univ,Fintype.card_fin,map_pow,
    NNReal.coe_pow,Real.log_pow] at hl
  apply (min_le_right _ _).trans
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hl

theorem limit (h : TreeIncidence owner) (hp : ∀ e, 0 < p e) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    Tendsto (fun n : ℕ => treeInf v owner p (tensorPower F n) / (n:ℝ)) atTop
      (𝓝 (regularized v owner p F)) := by
  have ha := subadd v owner p F h hp i hi
  have he : regularized v owner p F = ha.lim := by
    rw [regularized,Subadditive.lim]
    congr 1
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n+1,by simp,by simp⟩
    rintro ⟨n,hn,rfl⟩
    cases n with
    | zero => simp at hn
    | succ n => exact ⟨n,by simp⟩
  rw [he]
  exact ha.tendsto_lim (below v owner p F h hp i hi)

#print axioms subadd
#print axioms limit
end
end SmithGauge.Descent
