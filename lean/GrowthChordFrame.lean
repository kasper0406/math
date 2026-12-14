import GrowthChord

/-! Factor the multiplication flattening through a diagonally rescaled product frame. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset GrowthSpreadNext GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "γ" => (∑ t, g t)

abbrev Double (ι : Type) := (ι × ι) × (ι × ι)

def frame (u : τ → ℝ) : Matrix (Double ι) τ 𝕜 :=
  Matrix.of fun z t => (u t : 𝕜) *
    (unitFactor (B t) z.1.1 z.1.2 * unitFactor (C t) z.2.1 z.2.2)

def rows (w : τ → ℝ) : Matrix τ (ι × ι) 𝕜 :=
  Matrix.of fun t z => (w t : 𝕜) * unitFactor (A t) z.1 z.2

def target (ι : Type) [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Double ι) (ι × ι) 𝕜 :=
  Matrix.of fun jk im => if jk.1.1 = im.2 ∧ jk.1.2 = jk.2.1 ∧ jk.2.2 = im.1 then 1 else 0

variable (u w : τ → ℝ)

theorem exact_frame (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hu : ∀ t, u t*w t=g t) :
    frame B C u * rows A w = target ι 𝕜 := by
  ext ⟨⟨j,p⟩,k,l⟩ ⟨i,m⟩
  have he := congrArg (fun T => T (i,j,k) (l,m,p)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he
  rw [Matrix.mul_apply]
  refine Eq.trans (sum_congr rfl fun t _ => ?_) (he.trans ?_)
  · simp only [frame,rows,of_apply]
    rw [mul_mul_mul_comm,← RCLike.ofReal_mul,hu]
    simp only [growth,RCLike.ofReal_mul]
    conv_rhs => rw [← GrowthTurn.restore (A t) i m,← GrowthTurn.restore (B t) j p,
      ← GrowthTurn.restore (C t) k l]
    ring
  simp only [target,of_apply]
  split_ifs <;> grind

theorem target_gram : (target ι 𝕜)ᴴ * target ι 𝕜 =
    (n:𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) := by
  ext ⟨i,m⟩ ⟨l,p⟩ : 1
  simp [Matrix.mul_apply,Double,Fintype.sum_prod_type,target,Matrix.one_apply,ite_and,
    mul_ite]
  split_ifs <;> simp_all

omit [Fintype τ] in
theorem response (t : τ) (i j : ι) :
    ((frame B C u)ᴴ * target ι 𝕜) t (i,j) =
      (u t : 𝕜) * star ((unitFactor (B t) * unitFactor (C t)) j i) := by
  simp [Matrix.mul_apply,Double,Fintype.sum_prod_type,frame,target,ite_and,mul_ite,
    RCLike.star_def,RCLike.conj_ofReal,Finset.mul_sum]

theorem rows_bound : ‖rows A w‖^2 ≤ ∑ t, w t^2 := by
  rw [rowSquare]
  refine sum_le_sum fun t _ => ?_
  simp only [rows,of_apply,Fintype.sum_prod_type,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,
    ← mul_sum,← rowSquare]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (unit_le _))

theorem response_bound : ‖(frame B C u)ᴴ * target ι 𝕜‖^2 ≤ ∑ t, u t^2 := by
  rw [rowSquare]
  refine sum_le_sum fun t _ => ?_
  simp only [Fintype.sum_prod_type,response,norm_mul,norm_star,mul_pow,RCLike.norm_ofReal,
    sq_abs,← mul_sum]
  rw [sum_comm,← rowSquare]
  have hv := (frobenius_norm_mul (unitFactor (B t)) (unitFactor (C t))).trans
    ((mul_le_mul (unit_le _) (unit_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

#print axioms response_bound
#print axioms exact_frame
#print axioms target_gram
end
end GrowthChord
