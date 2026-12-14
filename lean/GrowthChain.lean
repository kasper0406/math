import GrowthFrontFixed

/-! Raw correlations keep both denominators from the original formula. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜

def raw (P : U) (D E : M) := amount P (unitFactor D) (unitFactor E)

theorem raw_nn (P : U) (D E : M) : 0 ≤ raw P D E := norm_nonneg _

theorem raw_comm (P : U) (hp : Proj P) (D E : M) :
    raw P D E = raw P E D := amount_comm P hp _ _

theorem raw_eq (P : U) (D E : M) :
    raw P D E = ‖applyP P (unitFactor D)‖ * corr (direction P (unitFactor D)) E := by
  let X := applyP P (unitFactor D)
  have he : (‖X‖ : 𝕜) • unitFactor X = X := by
    ext i j
    exact GrowthTurn.restore _ _ _
  change ‖(Xᴴ * unitFactor E).trace‖ = ‖X‖ * corr (unitFactor X) E
  conv_lhs => rw [← he]
  rw [conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,norm_mul,norm_star,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rfl

theorem raw_self (P : U) (hp : Proj P) (D : M) :
    raw P D D = ‖applyP P (unitFactor D)‖^2 := by
  rw [raw,amount,compression _ hp _ _ (idem P hp.2 _),trace_mul_comm,square_trace,
    RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]

theorem restore (P : U) (D E : M) :
    amount P D E = ‖D‖ * ‖E‖ * raw P D E := by
  have he (V : M) : (‖V‖ : 𝕜) • unitFactor V = V := by
    ext i j
    exact GrowthTurn.restore _ _ _
  have hx : (‖D‖ : 𝕜) • applyP P (unitFactor D) = applyP P D := by
    conv_rhs => rw [← he D]
    ext i j
    simp only [applyP,of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  unfold raw amount
  conv_lhs => rw [← hx,← he E]
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,norm_mul,norm_mul,norm_star,RCLike.norm_ofReal,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),mul_assoc]

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))

omit [Fintype τ] in
theorem flow_raw (t s : τ) :
    flow A B C P Q R t s = g t * (g s *
      (raw P (A t) (A s) * raw Q (B t) (B s) * raw R (C t) (C s))) := by
  simp only [flow,restore,growth]
  ring

theorem raw_bound (hp : Proj P) {k : ℝ} (hA : Bounded A B C P k) (s : τ) :
    ∑ t, g t * (raw P (A t) (A s))^2 ≤ k * ‖applyP P (unitFactor (A s))‖^2 := by
  let X := direction P (unitFactor (A s))
  have hs : ∑ t, g t * (corr X (A t))^2 ≤ k := hA X (fixed P hp _) (unit_le _)
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [raw_comm _ hp,raw_eq,mul_pow]
  exact mul_left_comm _ _ _

theorem clipped (hp : Proj P) {k : ℝ} (hA : Bounded A B C P k) (s : τ) :
    g s * ‖applyP P (unitFactor (A s))‖^2 ≤ k := by
  let X := direction P (unitFactor (A s))
  have hs : ∑ t, g t * (corr X (A t))^2 ≤ k := hA X (fixed P hp _) (unit_le _)
  have hh : corr X (A s) = ‖applyP P (unitFactor (A s))‖ := by
    rw [corr,show X = _ from rfl,dot_self P hp,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [← hh]
  exact (single_le_sum (f:=fun t => g t * (corr X (A t))^2)
    (fun t _ => by unfold growth; positivity) (mem_univ s)).trans hs

#print axioms clipped
#print axioms raw_bound
end
end GrowthChain
