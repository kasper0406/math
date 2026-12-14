import GrowthOrbitPenalty

/-! A matching upper bound by retaining a list, cancelling it, then
using all elementary products. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthBasis.Dual
variable {K T U : Type} [Fintype K] [Fintype T] [Fintype U]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix K K ℂ
local notation "r" => (Fintype.card T:ℝ)
variable {D E H : T → Matrix K K ℂ} {μ b : ℝ}

variable [DecidableEq K]
local notation "I" => K × K × K

open GrowthCross.Walsh in
theorem cancel (A B C : T → L) :
    ∃ X Y Z : T ⊕ I → L,
      (∑ t, term (A t) (B t) (C t)) + ∑ i, term (X i) (Y i) (Z i) = 1 ∧
      (∑ i, growth (X i) (Y i) (Z i)) =
        (∑ t, growth (A t) (B t) (C t)) + (Fintype.card K:ℝ)^3 := by
  let v := fun _ : I => (1:ℂ)
  obtain ⟨he,hc⟩ := GrowthCross.Walsh.upper v
  refine ⟨Sum.elim (fun t => -A t) (left v),Sum.elim B mid,Sum.elim C right,?_,?_⟩
  · have hh (t) : term (-(A t)) (B t) (C t) = -term (A t) (B t) (C t) := by
      ext ⟨i,j,k⟩ ⟨l,s,w⟩
      simp only [term_apply,Matrix.neg_apply,neg_mul]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hh,sum_neg_distrib,he,add_neg_cancel_left]
    exact diagonal_one
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,hc,v,norm_one,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul]
  simp [growth,pow_succ,mul_assoc]

#print axioms cancel
end
end GrowthOrbit
