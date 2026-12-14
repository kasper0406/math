import GrowthCrossWalshWeight
import GrowthOrbitProject

/-! Flipping any subset of the diagonal summands does not increase the
trilinear norm. A tight frame changes that norm by an explicit scale. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K L T : Type} [Fintype K] [Fintype L] [Fintype T]
local notation "M" => Matrix K K ℂ
local notation "V" => Matrix L L ℂ
local notation "I" => L × L × L

theorem flip_indices [DecidableEq L] (f : T → I) (hf : Function.Injective f) (A B C : V) :
    ‖(A * (B * C)).trace - 2*∑ t, term A B C (f t) (f t)‖ ≤ growth A B C := by
  classical
  let S := univ.image f
  let w (i : I) := term A B C i i
  have he : ∑ t, term A B C (f t) (f t) = ∑ i, if i ∈ S then w i else 0 := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp]
    change ∑ t, w (f t) = ∑ a ∈ univ.image f, w a
    rw [sum_image hf.injOn]
  rw [← term_trace,he,Matrix.trace,Finset.mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (GrowthCross.Walsh.diagonal_cost A B C))
  refine sum_le_sum fun i _ => ?_
  change ‖w i - 2*(if i ∈ S then w i else 0)‖ ≤ ‖w i‖
  split
  · rw [show w i - 2*w i = -w i by ring,norm_neg]
  simp

def columns (x : L → K → ℂ) : Matrix K L ℂ := of fun k i => x i k
def encode (x y : L → K → ℂ) (A : M) : V := (columns x)ᴴ * A * columns y

omit [Fintype K] in
theorem col_sum (x : L → K → ℂ) :
    columns x * (columns x)ᴴ = ∑ i, proj (x i) := by
  ext i j
  simp only [columns,Matrix.mul_apply,conjTranspose_apply,of_apply,Matrix.sum_apply,
    proj,leg,vecMulVec_apply]

omit [Fintype L] in
theorem encode_entry (x y : L → K → ℂ) (A : M) (i j : L) :
    encode x y A i j = ((leg (x i) (y j))ᴴ * A).trace := by
  simp only [encode,columns,Matrix.trace,diag_apply,of_apply,conjTranspose_apply,
    leg,vecMulVec_apply,Matrix.mul_apply,Finset.sum_mul,star_mul,star_star]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

variable [DecidableEq K] (x y z : L → K → ℂ) (r : ℝ)
variable (hx : ∑ i, proj (x i) = (r:ℂ) • (1:Matrix K K ℂ))
    (hy : ∑ i, proj (y i) = (r:ℂ) • (1:Matrix K K ℂ)) (hz : ∑ i, proj (z i) = (r:ℂ) • (1:Matrix K K ℂ))

include hy in
theorem encode_mul (A B : M) :
    encode x y A * encode y z B = (r:ℂ) • encode x z (A * B) := by
  simp only [encode,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (columns y),col_sum,hy]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]

include hx in
theorem encode_trace (A : M) : (encode x x A).trace = (r:ℂ) * A.trace := by
  rw [encode,Matrix.trace_mul_comm,← Matrix.mul_assoc,col_sum,hx,Matrix.smul_mul,Matrix.one_mul,
    trace_smul,smul_eq_mul]

include hx hy in
theorem encode_norm (hr : 0 ≤ r) (A : M) : ‖encode x y A‖ = r*‖A‖ := by
  classical
  have ha : (encode x y A)ᴴ = encode y x Aᴴ := by
    simp [encode,Matrix.mul_assoc]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  apply Complex.ofReal_injective
  have hs := square_trace (encode x y A)
  simp only [RCLike.ofReal_eq_complex_ofReal] at hs
  rw [← hs,ha,encode_mul x y x r hy,trace_smul,encode_trace x r hx,square_trace,
    smul_eq_mul,Complex.ofReal_pow,Complex.ofReal_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]
  ring

#print axioms flip_indices
#print axioms encode_norm
end
end GrowthMub
