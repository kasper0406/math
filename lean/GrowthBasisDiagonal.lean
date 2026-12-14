import GrowthBasisSVD
import GrowthBasisHolder

/-! A diagonal output coefficient imposes a stronger label cap even
if the conditional law depends on the basis. -/
namespace GrowthBasis
open Matrix GrowthExact GrowthConditional GrowthRecord Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι ℂ
local notation "U" => unitaryGroup ι ℂ
local notation "N" => (Fintype.card ι : ℝ)^3
local notation "R" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "G" => (∑ t, g t)

abbrev Test (q : τ × ι × ι → ℝ) :=
  GrowthRecord.Budget q (corners A B C) (edge A B C)
    (fun t => growth (A t) (B t) (C t)) ((Fintype.card ι : ℝ)^3)


variable {q : τ × ι × ι → ℝ}

theorem atom (h : Test A B C q) (t : τ) (i k : ι) :
    N * q (t,i,k) ≤ √(leftMass A i t) * √(rightMass B k t) * ‖C t k i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := h.paid (t,i,k)
  rw [← (prices A B C t i (i,k)).2,mul_pow ‖_‖ ‖_‖,
    (lengths A B C i (i,k) t).2.2.1,(lengths A B C i (i,k) t).2.2.2] at he
  rw [mul_pow _ ‖_‖,mul_pow (√_) (√_),sq_sqrt (by unfold leftMass; positivity),
    sq_sqrt (by unfold rightMass; positivity),mul_assoc]
  exact he

theorem label_cap (h : Test A B C q) (t : τ) (ht : Sparse (C t)) :
    (N * mass q t)^3 ≤ (g t)^2 := by
  let x (i : ι) := N * q (t,i,i)
  have he : N * mass q t = ∑ i, x i := by
    rw [mass,Finset.mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · intro k _ hki
      have hh := atom A B C h t i k
      rw [ht _ _ hki,norm_zero,mul_zero] at hh
      exact le_antisymm hh (mul_nonneg h.positive.le (h.nonnegative _))
    simp
  rw [he]
  have hh := cube x (fun i => √(leftMass A i t)) (fun k => √(rightMass B k t))
    (fun i => ‖C t i i‖) (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
    (fun _ => norm_nonneg _) (fun _ => mul_nonneg h.positive.le (h.nonnegative _))
    (fun _ => h.capped _) (fun i => atom A B C h t i i)
  have ha (i) : 0 ≤ leftMass A i t := by unfold leftMass; positivity
  have hb (i) : 0 ≤ rightMass B i t := by unfold rightMass; positivity
  simp only [sq_sqrt (ha _),sq_sqrt (hb _),GrowthConditional.rows,GrowthConditional.cols] at hh
  unfold growth
  rw [mul_pow,mul_pow]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [GrowthAlignment.rowSquare]
  exact sum_le_sum fun i _ => single_le_sum (f:=fun k => ‖C t i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

#print axioms atom
#print axioms label_cap
end
end GrowthBasis
