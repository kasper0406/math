import GrowthTurnCount

/-! The signed trace can only be distributed over many distinct
singular directions at a cost. A partial polar factor tests those
directions whose trace contribution is positive. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι 𝕜

def adjust (A : M) (d : ι → ℝ) : M :=
  ∑ i, (d i : 𝕜) • outer (a A i) (c A i)

theorem adjust_matrix (A : M) (d : ι → ℝ) :
    adjust A d = (unitFactor A * Q A) * diagonal (RCLike.ofReal ∘ d) * (Q A)ᴴ := by
  ext j k
  rw [adjust,Matrix.sum_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,outer_entry,a,c,Matrix.of_apply,mul_diagonal,
    Function.comp_apply]
  ring

theorem adjust_cap (A : M) (d : ι → ℝ) (hd : ∀ i, (d i*sigma A i)^2 ≤ 1) :
    (1 - (adjust A d)ᴴ * adjust A d).PosSemidef := by
  let D : M := diagonal (RCLike.ofReal ∘ d)
  let L : M := 1 - Dᴴ * diagonal (fun i => ((sigma A i^2 : ℝ) : 𝕜)) * D
  have hL : L.PosSemidef := by
    have he : L = diagonal (fun i => ((1 - (d i*sigma A i)^2 : ℝ) : 𝕜)) := by
      ext i j
      by_cases h : i=j
      · subst j
        simp [L,D,RCLike.star_def]
        ring
      · simp [L,D,h]
    rw [he]
    exact PosSemidef.diagonal fun i => RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hd i))
  have hx := hL.mul_mul_conjTranspose_same (Q A)
  have he : (adjust A d)ᴴ * adjust A d =
      Q A * (Dᴴ * diagonal (fun i => ((sigma A i^2 : ℝ) : 𝕜)) * D) * (Q A)ᴴ := by
    rw [adjust_matrix,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,← spectral]
    simp only [D,Matrix.mul_assoc]
  unfold L at hx
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,unitary,← he] at hx

theorem adjust_trace (A B C : M) (d : ι → ℝ) (hd : ∀ i, (d i*sigma A i)^2 ≤ 1) :
    ∑ i, d i * gain A B C i ≤ growth A B C := by
  have h := (RCLike.nonneg_iff.mp
    ((adjust_cap A d hd).conjTranspose_mul_mul_same B).trace_nonneg).1
  have he : Bᴴ*((adjust A d)ᴴ*adjust A d*B) = (adjust A d*B)ᴴ * (adjust A d*B) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [Matrix.mul_assoc Bᴴ,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,he,trace_sub,map_sub,
    trace_mul_comm Bᴴ,square_trace,RCLike.ofReal_re,trace_mul_comm (adjust A d*B)ᴴ,
    square_trace,RCLike.ofReal_re,sub_nonneg] at h
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have ht : ∑ i, d i * gain A B C i =
      ‖A‖ * RCLike.re (adjust A d * (B*C)).trace := by
    simp only [adjust,Matrix.sum_mul,Matrix.trace_sum,map_sum,Matrix.smul_mul,trace_smul,
      smul_eq_mul,RCLike.re_ofReal_mul,gain,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,← Matrix.mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (GrowthCut.trace_bound _ _) (norm_nonneg _)) ?_
  rw [growth,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

def score (A B C : M) (i : ι) := min 1 (max 0 (gain A B C i))

theorem score_nonneg (A B C : M) (i : ι) : 0 ≤ score A B C i :=
  le_min zero_le_one (le_max_left _ _)

theorem score_zero (A B C : M) (i : ι) (hi : sigma A i = 0) : score A B C i = 0 := by
  have hu : a A i = 0 := norm_eq_zero.mp ((a_norm A i).trans hi)
  have he : outer (a A i) (c A i) = 0 := by ext; simp [outer,hu]
  simp [score,gain,he]

theorem score_cost (A B C : M) :
    ∑ i, score A B C i / sigma A i ≤ growth A B C := by
  let d := fun i => if 0 < gain A B C i then (sigma A i)⁻¹ else 0
  have hd (i : ι) : (d i*sigma A i)^2 ≤ 1 := by
    unfold d
    split
    · by_cases hi : sigma A i = 0
      · simp [hi]
      · simp [inv_mul_cancel₀ hi]
    · simp
  refine le_trans (sum_le_sum fun i _ => ?_) (adjust_trace A B C d hd)
  unfold d score
  split
  · next h =>
    rw [max_eq_right h.le,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (sigma_nonneg A i)
  · next h => simp [max_eq_left (le_of_not_gt h)]

#print axioms adjust_trace
#print axioms score_cost
end
end GrowthTurn
