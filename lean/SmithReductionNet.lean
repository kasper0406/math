import SmithReductionMatch
import SmithAdelicCompare

/-! Any mixed local basis produces feasible support scores on the reduction. -/
namespace SmithGauge.Reduction
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound IsLocalRing
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]

theorem local_scores (T : Tables v.valuationSubring owner r Q) (hr : ∀ e, 0 < r e)
    (D : Moves L r) {l : ℝ} {w : E → ℝ} (hl : 0 < l) (hw : ∀ e, 0 < w e) :
    ∃ (B : Tables (Residue v) owner r Q) (d : Scores r) (m : V → ℝ),
      evaluate owner r B 1 = evaluate owner r (fun x => residueTable v (T x)) 1 ∧
      Covered owner r B d m ∧
      dualCost r w d m ≤ l*cost v owner r (fun e => l/w e) (fun x => castTable v (T x)) 1 D := by
  choose U Y a he using fun h => factor v (D h)
  choose G H z t hp hg hh hc using fun e => matched v (hr e) (U (e,false)) (Y (e,false))
    (U (e,true)) (Y (e,true)) (a (e,false)) (a (e,true)) hl (hw e)
  let W : Moves (Residue v) r := fun h => if h.2 then H h.1 else G h.1
  let d : Scores r := fun h => if h.2 then t h.1 else z h.1
  have hd : ∀ h i j, (W h).val i j ≠ 0 → dir v (a h) j ≤ d h i := by
    rintro ⟨e,b⟩
    cases b
    · exact hg e
    · exact hh e
  let Z : Moves (Residue v) r := fun h => red v (Y h)
  let R : Tables (Residue v) owner r Q := fun x => residueTable v (T x)
  let A := move owner r R Z
  let B := move owner r A W
  let m := fun i => -vertex v (move owner r (fun x => castTable v (T x)) D i)
  have heval : evaluate owner r B 1 = evaluate owner r R 1 := by
    let N : Bonds (Residue v) r := fun e => pair 1 (Z (e,false)) (Z (e,true))
    have hj : (fun e => pair (N e) (W (e,false)) (W (e,true))) = (1 : Bonds (Residue v) r) :=
      funext hp
    funext u
    have hu := evaluate_gauge owner r A N W u
    rw [hj] at hu
    exact hu.trans (evaluate_gauge owner r R 1 Z u)
  have hcov : Covered owner r B d m := by
    intro i j hj
    unfold m
    rw [show D = _ from funext he]
    exact site v (T i) (fun h => U h.val) (fun h => Y h.val) (fun h => a h.val)
      (fun h => W h.val) (fun h => d h.val) (fun h => hd h.val) j hj
  refine ⟨B,_,_,heval,Adelic.rescale_cover owner r B d m hcov hl.le,?_⟩
  simp only [dualCost,m,cost,Finset.mul_sum,mul_neg,sum_neg_distrib,sub_neg_eq_add,mul_add]
  rw [add_comm]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun e _ => ?_
  rw [he,he (e,true)]
  exact hc e

#print axioms local_scores

end
end SmithGauge.Reduction
