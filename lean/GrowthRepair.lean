import GrowthFrame

/-! Exact replacement of one direction in a coefficient space. If the
direction is a sum of r outer products, the correction takes nr labels. -/
namespace GrowthRepair
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ σ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [Fintype σ]
local notation "M" => Matrix ι ι 𝕜
local notation "V" => Matrix Unit ι 𝕜

def dotF (D A : M) := (A * Dᴴ).trace
def cut (D A : M) := A - dotF D A • D

theorem cut_square (D A : M) (hd : ‖D‖ = 1) :
    ‖cut D A‖^2 + ‖dotF D A‖^2 = ‖A‖^2 := by
  have he := congrArg RCLike.re (square_trace (cut D A))
  have hc : (D * Aᴴ).trace = star (dotF D A) := by
    rw [dotF,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  have hw : (D * Dᴴ).trace = 1 := by rw [square_trace,hd]; simp
  rw [RCLike.ofReal_re,cut,conjTranspose_sub,conjTranspose_smul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,trace_sub,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,
    trace_smul,square_trace,hw,hc] at he
  rw [show (A * Dᴴ).trace = dotF D A from rfl] at he
  simp only [smul_eq_mul,mul_one,
    RCLike.star_def,RCLike.conj_mul,RCLike.mul_conj,← RCLike.ofReal_pow,map_sub,RCLike.ofReal_re] at he
  unfold cut
  linarith only [he]

/-- At least half the squared overlap is saved in relative cost. -/
theorem cut_save (D A B C : M) (hd : ‖D‖ = 1) :
    growth A B C * ‖dotF D (unitFactor A)‖^2 ≤
      2 * (growth A B C - growth (cut D A) B C) := by
  have h := cut_square D A hd
  rw [unitFactor,dotF,Matrix.smul_mul,trace_smul,smul_eq_mul,norm_mul,norm_inv,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg A)]
  change growth A B C * (‖A‖⁻¹ * ‖dotF D A‖)^2 ≤ _
  by_cases hz : A = 0
  · subst A
    simp [cut,dotF,growth]
  have ha := norm_pos_iff.mpr hz
  have haux : ‖A‖ * (‖A‖⁻¹ * ‖dotF D A‖)^2 ≤ 2*(‖A‖ - ‖cut D A‖) := by
    field_simp
    nlinarith only [h,sq_nonneg (‖A‖ - ‖cut D A‖)]
  unfold growth
  linarith only [mul_le_mul_of_nonneg_right haux (mul_nonneg (norm_nonneg B) (norm_nonneg C))]

def rightRow (w : V) (b : ι) : M :=
  Matrix.of fun j k => if k=b then w () j else 0

def leftRow (w : V) (b : ι) : M :=
  Matrix.of fun k i => if k=b then w () i else 0

omit [DecidableEq ι] in
theorem dot_sum (D A : M) : dotF D A = ∑ i, ∑ j, A i j * star (D i j) := by
  simp [dotF,Matrix.trace,Matrix.mul_apply]

variable (A B C : τ → Matrix ι ι 𝕜) (D : Matrix ι ι 𝕜) (u w : σ → Matrix Unit ι 𝕜)

/-- The correction for projecting out D is independent of the starting formula. -/
theorem exact_repair (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hu : ∀ i j : ι, star (D i j) = ∑ a : σ, (u a () i * w a () j : 𝕜)) :
    (∑ t, term (cut D (A t)) (B t) (C t)) +
      (∑ t : σ × ι, term D (rightRow (w t.1) t.2) (leftRow (u t.1) t.2)) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,r⟩
  have he (x y : ι) := congrArg (fun Z => Z (x,j,k) (l,y,r)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] at he
  have hproj : ∑ t, dotF D (A t) * (B t j r * C t k l) =
      if k=r then star (D l j) else 0 := by
    simp only [dot_sum,sum_mul]
    rw [sum_comm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    have hxy (x y : ι) :
        ∑ t, A t x y * star (D x y) * (B t j r * C t k l) =
          (if x=l ∧ j=y ∧ k=r then (1:𝕜) else 0) * star (D x y) := by
      rw [← he, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp only [hxy]
    simp [ite_and,ite_mul]
  have hc : (∑ t : σ × ι, term D (rightRow (w t.1) t.2) (leftRow (u t.1) t.2)
      (i,j,k) (l,m,r)) = D i m * (if k=r then star (D l j) else 0) := by
    rw [Fintype.sum_prod_type,hu]
    by_cases hz : k=r
    · subst k
      simp [term_apply,rightRow,leftRow,Finset.mul_sum,mul_comm]
    · simp [term_apply,rightRow,leftRow,hz,Ne.symm hz,ite_mul,mul_ite]
  rw [Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply,hc]
  simp only [cut,term_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sub_mul,sum_sub_distrib,he]
  have hx : (∑ t, dotF D (A t) * D i m * (B t j r * C t k l)) =
      D i m * (if k=r then star (D l j) else 0) := by
    rw [← hproj,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hx,sub_add_cancel]
  simp [Matrix.one_apply]

theorem cost_repair (hd : ‖D‖ = 1) :
    (∑ t : σ × ι, growth D (rightRow (w t.1) t.2) (leftRow (u t.1) t.2)) =
      (Fintype.card ι : ℝ) * ∑ a, ‖u a‖*‖w a‖ := by
  have hy (a : σ) (b : ι) : ‖rightRow (w a) b‖ = ‖w a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [GrowthAlignment.rowSquare,Fintype.sum_unique]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single b]
    · simp [rightRow]
    · intro i _ hi
      simp [rightRow,hi]
    · simp
  have hz (a : σ) (b : ι) : ‖leftRow (u a) b‖ = ‖u a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [GrowthAlignment.rowSquare,sum_eq_single b]
    · simp [GrowthAlignment.rowSquare,leftRow]
    · intro i _ hi
      simp [leftRow,hi]
    · simp
  rw [Fintype.sum_prod_type]
  simp only [growth,hd,hy,hz,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end GrowthRepair
