import GrowthFusionClip
import GrowthRouteBlock

/-! Leverage on the common first leg of shared dot products.
Only coefficients with equal second and third labels enter. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthGadget GrowthRoute
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H I ρ : Type} [RCLike 𝕜] [Fintype H] [Fintype I] [Fintype ρ]

def shared (v : ρ → Out 𝕜 H I) : Matrix H (H × I × I) 𝕜 :=
  Matrix.of fun h p => entry v p.1 (h,p.2)

def matched (v : ρ → Out 𝕜 H I) (h : H) : Matrix I I 𝕜 :=
  Matrix.of fun i j => entry v h (h,i,j)

def lev (P : Matrix H H 𝕜) (h : H) : ℝ := ‖Matrix.of fun _ : Unit => fun k => P h k‖

theorem lev_sq (P : Matrix H H 𝕜) : ∑ h, lev P h ^ 2 = ‖P‖^2 := by
  simp [lev,GrowthAlignment.rowSquare]

theorem lev_bound (P : Matrix H H 𝕜) (x : Row 𝕜 H) (h : H) :
    ‖(x * Pᵀ) () h‖ ≤ lev P h * ‖x‖ := by
  let R : Matrix Unit H 𝕜 := Matrix.of fun _ k => P h k
  have he : ‖(x * Pᵀ) () h‖ = ‖x * Rᵀ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [GrowthAlignment.rowSquare,Matrix.mul_apply,R]
  rw [he,lev,mul_comm]
  exact (Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])

-- Bilinear version of the projection estimate from GrowthGadget.
private theorem test (Q : Matrix I I 𝕜) (hq : Qᴴ = Q)
    (hi : Q*Q = Q) (x : 𝕜) (y z : Matrix Unit I 𝕜) :
    RCLike.re (Q * (x • (yᵀ * z))).trace ≤ ‖x‖ * (‖y‖ * ‖z‖) := by
  have hp : ‖Q * yᵀ‖ ≤ ‖y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [Matrix.frobenius_norm_transpose] using GrowthFrame.proj_contract Q hq hi yᵀ
  have ht (B : Matrix Unit Unit 𝕜) : ‖B.trace‖ = ‖B‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Matrix.trace,GrowthAlignment.rowSquare]
  rw [Matrix.mul_smul,← Matrix.mul_assoc,trace_smul,smul_eq_mul,trace_mul_comm]
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul,ht,mul_comm ‖y‖]
  exact mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (norm_nonneg _)

theorem matched_test (v : ρ → Out 𝕜 H I) (P : Matrix H H 𝕜)
    (hp : P * shared v = shared v) (h : H) (Q : Matrix I I 𝕜)
    (hq : Qᴴ = Q) (hi : Q*Q = Q) :
    RCLike.re (Q * matched v h).trace ≤ growth (part h ∘ v) * lev P h := by
  have he : matched v h = ∑ t, ((v t).x * Pᵀ) () h •
      ((retain h (v t).y)ᵀ * retain h (v t).z) := by
    ext i j
    change shared v h (h,i,j) = _
    rw [← hp, Matrix.mul_apply]
    simp only [shared,Matrix.of_apply,entry,value_apply,mul_sum,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_unique,retain,
      transpose_apply,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring
  rw [he,Matrix.mul_sum,trace_sum,map_sum,growth,sum_mul]
  refine sum_le_sum fun t _ => (test Q hq hi _ _ _).trans ?_
  rw [mul_comm _ (lev P h)]
  simp only [Function.comp_apply,mass,part]
  rw [← mul_assoc (lev P h)]
  exact mul_le_mul_of_nonneg_right (lev_bound P (v t).x h) (by positivity)

#print axioms matched_test
end
end GrowthFusion
