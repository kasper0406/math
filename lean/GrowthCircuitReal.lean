import GrowthCircuitPhase

/-! Complex products can be replaced by four real products while preserving
every real coefficient and increasing the total growth by at most four. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A 𝕜 : Type} [RCLike 𝕜] [Fintype H] [DecidableEq H] [Fintype A]

def price (X Y Z : A → Matrix H H 𝕜) := ∑ t, ‖X t‖ * ‖Y t‖ * ‖Z t‖

def coordPart (b : Bool) (x : ℂ) : ℝ := if b then x.im else x.re

def component (X : Matrix H H ℂ) (b : Bool) : Matrix H H ℝ :=
  Matrix.of fun i j => coordPart b (X i j)

theorem component_le (X : Matrix H H ℂ) (b : Bool) : ‖component X b‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [Real.norm_eq_abs]
  simp only [component,Matrix.of_apply,coordPart]
  split
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

def signedPart (Z : Matrix H H ℂ) (b c : Bool) :=
  if b || c then -component Z (xor b c) else component Z false

theorem signedPart_le (Z : Matrix H H ℂ) (b c : Bool) : ‖signedPart Z b c‖ ≤ ‖Z‖ := by
  unfold signedPart
  split
  · rw [norm_neg]; exact component_le _ _
  · exact component_le _ _

abbrev Four (A : Type) := A × Bool × Bool

theorem realify (X Y Z : A → Matrix H H ℂ) (hid : ∑ t, term (X t) (Y t) (Z t) = 1) :
    ∃ B C D : Four A → Matrix H H ℝ,
      (∑ s, term (B s) (C s) (D s) = 1) ∧ price B C D ≤ 4 * price X Y Z := by
  let B (s : Four A) := component (X s.1) s.2.1
  let C (s : Four A) := component (Y s.1) s.2.2
  let D (s : Four A) := signedPart (Z s.1) s.2.1 s.2.2
  refine ⟨B,C,D,?_,?_⟩
  · ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
    have hu := congrArg (fun M => (M (i,j,k) (l,m,n)).re) hid
    simp only [Matrix.sum_apply,term_apply,Complex.re_sum] at hu
    rw [Fintype.sum_prod_type,Matrix.sum_apply]
    have ht (t : A) :
        (∑ s : Bool × Bool, term (B (t,s)) (C (t,s)) (D (t,s)) (i,j,k) (l,m,n)) =
        (X t i m * (Y t j n * Z t k l)).re := by
      simp [Fintype.sum_prod_type,B,C,D,signedPart,component,
        coordPart,term_apply,Complex.mul_re,Complex.mul_im]
      ring
    simp only [Matrix.sum_apply,ht]
    rw [hu]
    simp [Matrix.one_apply,apply_ite Complex.re]
  · unfold price
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun t _ => ?_
    have h (s : Bool × Bool) : ‖B (t,s)‖ * ‖C (t,s)‖ * ‖D (t,s)‖ ≤
        ‖X t‖ * ‖Y t‖ * ‖Z t‖ :=
      mul_le_mul (mul_le_mul (component_le _ _) (component_le _ _) (norm_nonneg _)
        (norm_nonneg _)) (signedPart_le _ _ _) (norm_nonneg _) (by positivity)
    apply (sum_le_sum (s := univ) (fun s _ => h s)).trans
    simp [Fintype.card_prod]

#print axioms realify
end
end GrowthCircuit
