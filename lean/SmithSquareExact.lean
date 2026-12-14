import SmithSquareAlgebraic
import SmithDescentWitness
import SmithOverlapTree

/-! When a single factor adds against its own powers there is no regularization gap. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

variable (v : Valuation K ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)


include h hp hi in
theorem no_gap (ha : ∀ n : ℕ, n ≠ 0 →
    treeInf v owner p (physicalProduct (tensorPower F n) F) =
      treeInf v owner p (tensorPower F n) + treeInf v owner p F) :
    regularized v owner p F = treeInf v owner p F := by
  have he := Descent.first v owner p h hp F i hi
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · simpa only [he,Nat.cast_one,div_one] using regularized_le owner p v h hp F i hi 1 one_ne_zero
  have hall (n : ℕ) : treeInf v owner p (tensorPower F (n+1)) =
      ((n:ℝ)+1) * treeInf v owner p F := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      let m := n+1
      let e (x : V) : (Fin (m+1) → Q x) ≃ (Fin m → Q x) × Q x :=
        ⟨fun f => (fun j => f (Fin.castSucc j), f (Fin.last m)),
          fun z => Fin.snoc z.1 z.2, fun f => by ext j; cases j using Fin.lastCases <;> simp,
          fun z => by ext <;> simp⟩
      have hb := Descent.relabel v owner p h hp (physicalProduct (tensorPower F m) F)
        (fun x => (fun _ => i x,i x)) (mul_ne_zero (Descent.nonzero F i hi m) hi) e
      have hc : tensorPower F (m+1) = fun y => physicalProduct (tensorPower F m) F
          (fun x => e x (y x)) := by
        funext y
        unfold tensorPower physicalProduct
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [← hc,ha m (by unfold m;omega)] at hb
      refine hb.trans ?_
      unfold m
      rw [ih,Nat.cast_succ]; ring
  rintro _ ⟨n,rfl⟩
  dsimp only
  rw [hall,le_div_iff₀ (by positivity),mul_comm]

#print axioms Descent.first
#print axioms no_gap

end
end SmithGauge.Square
