import SmithBranchTree
import SmithSquareExact

/-! A binary certificate implies exact positive-power scaling. -/
namespace SmithGauge
open Matrix Finset Ultra Descent
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)
    {P : V → Type} [∀ x, Fintype (P x)]
    {X : Tables (norm v).valuationSubring owner r Q}
    {d : ∀ e, Fin (r e) → Ext v} {a : ∀ e, Price.Law (Fin (r e))} {G : Moves (Ext v) r}

/-- A mixed test against every prepared partner suffices. -/
theorem TreeIncidence.test_regular [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : ∀ {s : E → ℕ} {R : V → Type} [∀ x, Fintype (R x)]
        {Y : Tables (norm v).valuationSubring owner s R}
        {f : ∀ e, Fin (s e) → Ext v} {b : ∀ e, Price.Law (Fin (s e))},
      Certified (norm v) owner s p Y f b → ProductTest (norm v) X Y a b)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    : regularized v owner p (evaluate owner r T M) = treeInf v owner p (evaluate owner r T M) := by
  let F := evaluate owner r T M
  refine Square.no_gap v owner p h hc.positive F i hi ?_
  intro n _
  let Y := tensorPower F n
  let j := fun x (_ : Fin n) => i x
  have hj : Y j ≠ 0 := Descent.nonzero F i hi n
  have hs : treeInf v owner p (physicalProduct Y F) = treeInf v owner p (physicalProduct F Y) := by
    refine Eq.trans ?_ (Descent.relabel v owner p h hc.positive (physicalProduct F Y)
      (fun x => (i x,j x)) (mul_ne_zero hi hj) (fun x => Equiv.prodComm (Fin n → Q x) (Q x)))
    exact congrArg (treeInf v owner p) (funext fun y => mul_comm _ _)
  exact hs.trans ((h.test_left v owner r p T M ht hv hp hc ho i hi Y j hj).trans (add_comm _ _))

#print axioms TreeIncidence.test_regular

theorem TreeIncidence.binary_regular [IsAlgClosed K] (h : TreeIncidence owner)
    (ht : FullCuts owner r T M) (hv : DenseLengths v)
    (hp : Prepared (norm v) owner r p (mapTables (emb v) owner r T)
      (mapBonds (emb v) r M) G X d a)
    (hc : Certified (norm v) owner r p X d a) (ho : BinaryProfile owner r a)
    (i : ∀ x, Q x) (hi : evaluate owner r T M i ≠ 0)
    : regularized v owner p (evaluate owner r T M) = treeInf v owner p (evaluate owner r T M) := by
  let : IsAlgClosed (Residue (norm v)) := residue_ext_closed v
  exact h.test_regular v owner r p T M ht hv hp hc (fun hd => binary_test _ hc hd ho) i hi

#print axioms TreeIncidence.binary_regular
end
end SmithGauge
