import GrowthTripleBalance
import GrowthCut

/-! Spectral norm one in the same coordinates. -/
namespace GrowthTriple
open Matrix GrowthJoint.Three GrowthJoint.Fejer GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))


theorem trace_bound (A B : M) : ‖(A*B).trace‖ ≤ ‖A‖*‖B‖ := by
  let z := (A*B).trace
  have hh := GrowthCut.trace_bound (star z • A) B
  rw [Matrix.smul_mul, trace_smul,smul_eq_mul,norm_smul,norm_star] at hh
  change RCLike.re (star z * z) ≤ _ at hh
  rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re] at hh
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hz
  rw [sq,mul_assoc ‖z‖ ‖A‖] at hh
  exact hh

def pull (x : I → ℂ) : M := Matrix.of fun i j => (Xᴴ *ᵥ x) (i,j)

theorem pull_norm (hX : Orth X) (x : I → ℂ) :
    ‖pull X x‖ = Real.sqrt (∑ i, ‖x i‖^2) := by
  rw [← hX.star.energy x,Fintype.sum_prod_type,← Real.sqrt_sq (norm_nonneg (pull X x)),
    GrowthAlignment.rowSquare]
  rfl

omit [DecidableEq ι] in
theorem inner (i j k : ι) (x y z : I → ℂ) :
    ∑ p : D, star (X p.1 (i,j) * (Y p.2.1 (j,k) * Z p.2.2 (k,i))) *
      (x p.1 * y p.2.1 * z p.2.2) =
    pull X x i j * (pull Y y j k * pull Z z k i) := by
  rw [Fintype.sum_prod_type]
  simp only [pull,Matrix.of_apply,mulVec,dotProduct,conjTranspose_apply,star_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem pairing (x y z : I → ℂ) :
    (∑ p : D, star (target X Y Z p) * (x p.1 * y p.2.1 * z p.2.2)) =
    (pull X x * (pull Y y * pull Z z)).trace := by
  let f := fun (t : ι × ι × ι) (p : D) =>
    X p.1 (t.1,t.2.1) * (Y p.2.1 (t.2.1,t.2.2) * Z p.2.2 (t.2.2,t.1))
  have he (p : D) : target X Y Z p = ∑ t, f t p := by
    simp only [f,target,Fintype.sum_prod_type]
  simp only [he,star_sum,Finset.sum_mul]
  rw [sum_comm]
  conv_lhs =>
    rw [Fintype.sum_prod_type]
    arg 2
    ext i
    rw [Fintype.sum_prod_type]
  simp only [f,inner,Matrix.trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]

theorem dual (hX : Orth X) (hY : Orth Y) (hZ : Orth Z) (x y z : I → ℂ) :
    ‖∑ p : D, star (target X Y Z p) * (x p.1 * y p.2.1 * z p.2.2)‖ ≤
      Real.sqrt (∑ i, ‖x i‖^2) * Real.sqrt (∑ i, ‖y i‖^2) * Real.sqrt (∑ i, ‖z i‖^2) := by
  rw [pairing,← pull_norm X hX,← pull_norm Y hY,← pull_norm Z hZ,mul_assoc]
  exact (trace_bound _ _).trans (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (norm_nonneg _))

#print axioms pairing
#print axioms dual
end
end GrowthTriple
