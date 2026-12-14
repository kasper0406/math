import GrowthFusionProjection
import GrowthBatchMM
import GrowthInternalSlice

/-! A rank-sensitive obstruction without character, group, positivity,
or support assumptions. Only the first flattening has a rank budget. -/
namespace GrowthFusion
open Matrix Finset GrowthShared GrowthBatch GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H I J K ρ : Type} [RCLike 𝕜] [Fintype H]
  [Fintype I] [Fintype J] [Fintype K] [Fintype ρ]

def flat (v : ρ → Atom 𝕜 I J K) : Matrix I (J × K) 𝕜 :=
  Matrix.of fun i p => value v ((),(),()) (i,p)

def active (v : ρ → Many 𝕜 H I J K) (h : H) (p : I × J × K) : 𝕜 :=
  flat v (h,p.1,p.2.1) ((h,p.2.1,p.2.2),(h,p.2.2,p.1))

def slice (h : H) (x : Row 𝕜 (H × I × J)) : Matrix I J ℝ :=
  Matrix.of fun i j => ‖x () (h,i,j)‖

omit [Fintype H] in
theorem slice_eq (h : H) (x : Row 𝕜 (H × I × J)) :
    ‖slice h x‖ = ‖retain h x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [GrowthAlignment.rowSquare,Fintype.sum_prod_type,retain,slice]

theorem slice_energy (x : Row 𝕜 (H × I × J)) :
    ∑ h, ‖slice h x‖^2 = ‖x‖^2 := by
  simp only [slice_eq,row_sq,retain,Fintype.sum_prod_type,Matrix.of_apply]

theorem slice_bound (P : Matrix (H × I × J) (H × I × J) 𝕜)
    (x : Row 𝕜 (H × I × J)) (h : H) :
    ‖slice h (x * Pᵀ)‖ ≤ ‖block P h‖ * ‖x‖ := by
  have he : retain h (x * Pᵀ) = x * (block P h)ᵀ := by
    ext i j
    simp [block,retain,Matrix.mul_apply]
  rw [slice_eq,he,mul_comm,← Matrix.frobenius_norm_transpose (block P h)]
  exact Matrix.frobenius_norm_mul _ _

def charge (v : ρ → Many 𝕜 H I J K) (h : H) : ℝ :=
  ∑ t, ‖(v t).x‖ * (‖slice h (v t).y‖ * ‖slice h (v t).z‖)

theorem charge_le (v : ρ → Many 𝕜 H I J K) :
    ∑ h, charge v h ≤ growth v := by
  unfold charge growth
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← slice_energy (v t).y,← slice_energy (v t).z]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem active_bound (v : ρ → Many 𝕜 H I J K)
    (P : Matrix (H × I × J) (H × I × J) 𝕜) (hp : P * flat v = flat v) (h : H) :
    ∑ p, ‖active v h p‖ ≤ ‖block P h‖ * charge v h := by
  have he (i : H × I × J) (j : H × J × K) (k : H × K × I) :
      flat v i (j,k) = ∑ t, ((v t).x * Pᵀ) () i * ((v t).y () j * (v t).z () k) := by
    rw [← hp,Matrix.mul_apply]
    simp only [flat,Matrix.of_apply,value_apply,mul_sum,Matrix.mul_apply,transpose_apply,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => by ring
  calc
    _ ≤ ∑ p : I × J × K, ∑ t, slice h ((v t).x * Pᵀ) p.1 p.2.1 *
        (slice h (v t).y p.2.1 p.2.2 * slice h (v t).z p.2.2 p.1) := by
      refine sum_le_sum fun p _ => ?_
      rw [active,he]
      exact (norm_sum_le _ _).trans (by simp [slice])
    _ ≤ _ := by
      rw [sum_comm,charge,mul_sum]
      refine sum_le_sum fun t _ => ?_
      apply (GrowthInternal.triangle _ _ _).trans
      rw [← mul_assoc ‖block P h‖]
      exact mul_le_mul_of_nonneg_right (slice_bound _ _ _) (by positivity)

/-- Each label contributes at least S in total absolute matched coefficients.
No hypotheses on the other coefficients or on the number of output terms. -/
theorem labels (v : ρ → Many 𝕜 H I J K) (S : ℝ) (hs : 0 ≤ S)
    (he : ∀ h, S ≤ ∑ p, ‖active v h p‖) :
    Real.sqrt (Fintype.card H) * Fintype.card H * S ≤
      Real.sqrt (flat v).rank * growth v := by
  obtain ⟨P,hp,hn⟩ := support (flat v)
  apply moments (fun h => ‖block P h‖) (charge v) (fun _ => norm_nonneg _)
    (fun h => by unfold charge; positivity) S _ _ hs
    (by unfold growth mass; positivity) (by positivity) _ _ (charge_le v)
  · exact fun h => (he h).trans (active_bound v P hp h)
  · exact (block_energy P).trans hn |>.le

#print axioms labels
end
end GrowthFusion
