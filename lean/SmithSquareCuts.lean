import SmithSquareCompare
import SmithOverlapSlope

/-! A rank-one cut remains rank at most one on every grouped power. -/
namespace SmithGauge.Square
open SmithGauge.Weak UniformSpace Module
open scoped NNReal
noncomputable section

variable {K L : Type} [Field K] [Field L]

open Matrix Finset
variable (v : Valuation K ℝ≥0)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (p : E → ℝ)
    (h : TreeIncidence owner) (hp : ∀ e, 0 < p e)

open Descent

variable {Q : V → Type} [∀ x, Fintype (Q x)] (F : (∀ x,Q x) → K)
    (i : ∀ x,Q x) (hi : F i ≠ 0)


include hi in
theorem thin (s : V → Bool) (ht : (of fun a b => F (splice s a b)).rank ≤ 1) (m : ℕ) :
    (of fun a b => tensorPower F m (splice s a b)).rank ≤ 1 := by
  let X := of fun a b => F (splice s a b)
  have he (a b) : F (splice s a b) = F (splice s a i) * (F (splice s i b) / F i) := by
    have hz : (X.submatrix ![a,i] ![b,i]).det = 0 := by
      by_contra hn
      have hh := (rank_of_det_ne_zero hn).symm.le.trans ((rank_submatrix_le X _ _).trans ht)
      simp at hh
    simp only [det_fin_two,submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one,X,
      Matrix.of_apply,show splice s i i = i by ext; simp [splice]] at hz
    rw [← mul_div_assoc,eq_div_iff hi]
    exact sub_eq_zero.mp hz
  let u := fun a : ∀ x, Fin m → Q x => ∏ z, F (splice s (fun x => a x z) i)
  let t := fun b : ∀ x, Fin m → Q x => ∏ z, (F (splice s i (fun x => b x z)) / F i)
  have hh : (of fun a b => tensorPower F m (splice s a b)) = vecMulVec u t := by
    ext a b : 1
    simp only [of_apply,tensorPower,vecMulVec_apply,u,t,← prod_mul_distrib]
    refine prod_congr rfl fun z _ => ?_
    have he' : (fun x => splice s a b x z) = splice s (fun x => a x z) (fun x => b x z) := by
      funext x
      simp only [splice]
      split <;> rfl
    rw [he',he]
  rw [hh]
  exact rank_vecMulVec_le _ _

variable {P : V → Type} [∀ x,Fintype (P x)] (H : (∀ x,P x) → K)
    (j : ∀ x,P x) (hj : H j ≠ 0)

include hi hj in
theorem grouped (hb : OverlapRanks owner F H) (m : ℕ) :
    OverlapRanks owner (tensorPower F m) (tensorPower H m) := by
  intro x
  rcases hb x with he|⟨l,k,hne,ht⟩
  · exact Or.inl he
  refine Or.inr ⟨l,k,hne,fun z hz s hs => ?_⟩
  exact (ht z hz s hs).imp (fun hf => thin F i hi s hf m) (fun hg => thin H j hj s hg m)

#print axioms grouped

end
end SmithGauge.Square
