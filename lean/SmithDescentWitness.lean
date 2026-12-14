import SmithDescentLaws
import SmithDescentIntegral

/-! Any strict drop under a scalar extension with bounded descent
forces strict subadditivity at an explicit finite power. -/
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
theorem first :
    treeInf v owner p (tensorPower F 1) = treeInf v owner p F := by
  let e (x : V) : (Fin 1 → Q x) ≃ Q x :=
    ⟨fun f => f 0,fun j _ => j,fun y => funext fun i => by fin_cases i; rfl,fun _ => rfl⟩
  refine Eq.trans ?_ (relabel v owner p h hp F i hi e)
  exact congrArg (treeInf v owner p) (funext fun y => by simp [tensorPower,e])

include h hp hi in
theorem multiple (n : ℕ) (hn : 0 < n) :
    treeInf v owner p (tensorPower F n) ≤ n * treeInf v owner p F := by
  induction n, hn using Nat.le_induction with
  | base => simp [first v owner p h hp F i hi]
  | succ n _ ih =>
    apply (subadd v owner p F h hp i hi n 1).trans
    dsimp only
    rw [first v owner p h hp F i hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih le_rfl

include h hp hi in
theorem all_iff :
    regularized v owner p F = treeInf v owner p F ↔
      ∀ n : ℕ, 0 < n → treeInf v owner p (tensorPower F n) = n * treeInf v owner p F := by
  constructor
  · intro he n hn
    have hu := regularized_le owner p v h hp F i hi n hn.ne'
    rw [he,le_div_iff₀ (by positivity),mul_comm] at hu
    exact le_antisymm (multiple v owner p h hp F i hi n hn) hu
  intro he
  apply tendsto_nhds_unique (limit v owner p F h hp i hi)
  apply Tendsto.congr' _ (tendsto_const_nhds (x := treeInf v owner p F))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [he n hn,mul_div_cancel_left₀ _ (by positivity)]

variable {L : Type} [Field L] (w : Valuation L ℝ≥0) (φ : K →+* L)
    (C : ℝ) (hb : ∀ n : ℕ, treeInf v owner p (tensorPower F n) ≤
      treeInf w owner p (fun y => φ (tensorPower F n y)) + C)

include h hp hi hb in
theorem witness (n : ℕ) (hn : 0 < n)
    (hg : C < n * (treeInf v owner p F - treeInf w owner p (fun x => φ (F x)))) :
    treeInf v owner p (tensorPower F n) < n * treeInf v owner p F := by
  have he := multiple w owner p h hp (fun x => φ (F x)) i
    ((map_ne_zero_iff _ φ.injective).mpr hi) n hn
  rw [map_power] at he
  linarith [hb n]

include h hp hi hb in
theorem strict_drop (hd : treeInf w owner p (fun x => φ (F x)) < treeInf v owner p F) :
    ∀ᶠ n : ℕ in atTop, treeInf v owner p (tensorPower F n) < n * treeInf v owner p F := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (C / (treeInf v owner p F - treeInf w owner p (fun x => φ (F x))))),
    eventually_gt_atTop 0] with n hu hn
  exact witness v owner p h hp F i hi w φ C hb n hn ((div_lt_iff₀ (sub_pos.mpr hd)).mp hu)

#print axioms multiple
#print axioms all_iff
#print axioms witness
#print axioms strict_drop
end
end SmithGauge.Descent
