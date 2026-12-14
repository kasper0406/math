import SmithLimitSite

/-! A uniform O(λ) price for passing from arbitrary local bases to
support certificates. The constant is independent of every weight. -/
namespace SmithGauge.Limit
open Matrix Finset SmithVariation SmithEdge SmithChart SmithEndpoints SmithCompound
open Filter Topology Ultra Reduction
open scoped NNReal
noncomputable section

variable {L : Type} [Field L] (v : Valuation L ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (T : Tables L owner r Q)

theorem orbit (hr : ∀ e, 0 < r e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D : Moves L r) (l : ℝ) (w : E → ℝ), 0 < l → (∀ e, 0 < w e) →
      ∃ u ∈ supportValues owner w (fun x => emb v (evaluate owner r T 1 x)),
        u ≤ l*cost v owner r (fun e => l/w e) T 1 D + l*B := by
  obtain ⟨C,hC,hU⟩ := Limit.uniform v owner r T
  let c := fun i => C + ∑ _ : Ends owner i, C
  refine ⟨∑ i, c i, sum_nonneg (fun _ _ => add_nonneg hC (sum_nonneg (fun _ _ => hC))),?_⟩
  intro D l w hl hw
  choose U Y a he using fun h => factor v (D h)
  obtain ⟨Z,hS,hM⟩ := hU Y
  choose G H z t hp hg hh hc using fun e => Limit.matched v (hr e) (U (e,false)) (Y (e,false))
    (U (e,true)) (Y (e,true)) (Z (e,false)) (Z (e,true)) hC (hM e)
    (a (e,false)) (a (e,true)) hl (hw e)
  let W : Moves (Ext v) r := fun h => if h.2 then H h.1 else G h.1
  let d : Scores r := fun h => if h.2 then t h.1 else z h.1
  have hd : ∀ h i j, (W h).val i j ≠ 0 → dir v (a h) j - C ≤ d h i := by
    rintro ⟨e,b⟩
    cases b
    · exact hg e
    · exact hh e
  let R := mapTables (emb v) owner r T
  let A := move owner r R Z
  let B := move owner r A W
  let m := fun i => -vertex v (move owner r T D i) - c i
  have heval : evaluate owner r B 1 = evaluate owner r R 1 := by
    let N : Bonds (Ext v) r := fun e => pair 1 (Z (e,false)) (Z (e,true))
    have hj : (fun e => pair (N e) (W (e,false)) (W (e,true))) = (1 : Bonds (Ext v) r) :=
      funext hp
    funext u
    have hu := evaluate_gauge owner r A N W u
    rw [hj] at hu
    exact hu.trans (evaluate_gauge owner r R 1 Z u)
  have hcov : Covered owner r B d m := by
    intro i j hj
    unfold m
    rw [show D = _ from funext he]
    exact Limit.site v (T i) (A i) (fun h => U h.val) (fun h => Y h.val) (hS i)
      (fun h => a h.val) (fun h => W h.val) (fun h => d h.val) (fun h => hd h.val) j hj
  have heq : evaluate owner r B 1 = fun x => emb v (evaluate owner r T 1 x) := by
    rw [heval]
    funext x
    have hh := map_evaluate owner r T 1 (emb v) x
    rw [bonds_one] at hh
    exact hh
  refine ⟨_,⟨r,B,_,_,heq,Adelic.rescale_cover owner r B d m hcov hl.le,rfl⟩,?_⟩
  have hm : (∑ e, partitionFee (w e) (Adelic.reweight r l d (e,false))
      (Adelic.reweight r l d (e,true))) ≤ l*(∑ e, logCost v (l/w e)
      (pair ((1 : Bonds L r) e) (D (e,false)) (D (e,true)))) := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [he,he (e,true)]
    exact hc e
  unfold cost dualCost m
  rw [← mul_sum,sum_sub_distrib,sum_neg_distrib]
  linarith

#print axioms orbit

end
end SmithGauge.Limit
