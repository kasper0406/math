import GrowthOrbitTable

/-! The squared error is computed from ordinary transition probabilities. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthMub
variable {K T : Type} [Fintype K] [Fintype T]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix (K × K) (K × K) ℂ
local notation "n" => (Fintype.card K:ℝ)

variable (p : T → ℝ) (y z : T → K → ℂ)

def mix := ∑ t, (p t:ℂ) • (proj (y t) ⊗ₖ proj (z t))

theorem mix_trace (hy : ∀ t, ∑ i, ‖y t i‖^2 = 1) (hz : ∀ t, ∑ i, ‖z t i‖^2 = 1) :
    (mix p y z).trace = ((∑ t, p t:ℝ):ℂ) := by
  have he (t) := proj_trace _ (hy t)
  have hf (t) := proj_trace _ (hz t)
  simp [mix,trace_sum,trace_smul,trace_kronecker,he,hf]

theorem energy [DecidableEq K] :
    ‖mix p y z‖^2 = ∑ t, ∑ s, p t * p s *
      (transition (y t) (y s) * transition (z t) (z s)) := by
  apply Complex.ofReal_injective
  refine (GrowthExact.square_trace (mix p y z)).symm.trans ?_
  simp only [mix,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [conjTranspose_smul,conjTranspose_kronecker,Matrix.smul_mul,Matrix.mul_smul,
    ← mul_kronecker_mul,trace_smul,trace_smul,trace_kronecker,overlap,overlap]
  simp [mul_assoc]

theorem self (v : K → ℂ) (hv : ∑ i, ‖v i‖^2 = 1) : transition v v = 1 := by
  have h : ∑ i, star (v i) * v i = 1 := by
    rw [← Complex.ofReal_one,← hv]
    simp [RCLike.star_def,RCLike.conj_mul]
  rw [transition,h,norm_one,one_pow]

theorem nonneg (v u : K → ℂ) : 0 ≤ transition v u := sq_nonneg _

#print axioms mix_trace
#print axioms energy
end
end GrowthOrbit
