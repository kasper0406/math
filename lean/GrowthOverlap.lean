import GrowthAligned
import GrowthCut
import GrowthSpan

/-! Positive overlaps of aligned cyclic summands, including compressed rows. -/
namespace GrowthOverlap
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]

def atom (u v w : Matrix Unit ι 𝕜) := term (uᴴ*v) (vᴴ*w) (wᴴ*u)

def partialSum (g : τ → ℝ) (u v w : τ → Matrix Unit ι 𝕜) (J : Finset τ) :=
  ∑ t ∈ J, (g t : 𝕜) • atom (u t) (v t) (w t)

omit [Fintype ι] [DecidableEq ι] in
theorem atom_kronecker (u v w : Matrix Unit ι 𝕜) :
    atom u v w = (uᴴ*u) ⊗ₖ ((vᴴ*v) ⊗ₖ (wᴴ*w)) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp only [atom, term_apply, Matrix.mul_apply, Fintype.sum_unique, kronecker_apply,
    conjTranspose_apply]
  ring

omit [DecidableEq ι] in
private theorem row_pair (x y : Matrix Unit ι 𝕜) :
    ((xᴴ*x)*(yᴴ*y)ᴴ).trace = ((‖x*yᴴ‖^2 : ℝ) : 𝕜) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc xᴴ, trace_mul_comm xᴴ,
    ← Matrix.mul_assoc x, Matrix.mul_assoc (x*yᴴ), ← square_trace, conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq ι] in
theorem atom_pair (u v w x y z : Matrix Unit ι 𝕜) :
    (atom u v w * (atom x y z)ᴴ).trace =
      ((‖u*xᴴ‖^2 * (‖v*yᴴ‖^2 * ‖w*zᴴ‖^2) : ℝ) : 𝕜) := by
  rw [atom_kronecker, atom_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker,
    row_pair, row_pair, row_pair, RCLike.ofReal_mul, RCLike.ofReal_mul]

variable (g : τ → ℝ) (u v w : τ → Matrix Unit ι 𝕜)

/-- Retained trace per summand, allowing unit, subunit, or zero rows. -/
def mass (t : τ) := g t * (‖u t‖^2 * (‖v t‖^2 * ‖w t‖^2))

def kernel (i j : τ) := g i * (g j *
  (‖u i*(u j)ᴴ‖^2 * (‖v i*(v j)ᴴ‖^2 * ‖w i*(w j)ᴴ‖^2)))

omit [DecidableEq ι] in
theorem trace_partial (J : Finset τ) :
    RCLike.re (partialSum g u v w J).trace = ∑ t ∈ J, mass g u v w t := by
  rw [partialSum, trace_sum, map_sum]
  apply sum_congr rfl
  intro t _
  rw [trace_smul, smul_eq_mul, atom_kronecker, trace_kronecker, trace_kronecker,
    trace_mul_comm (u t)ᴴ, trace_mul_comm (v t)ᴴ, trace_mul_comm (w t)ᴴ,
    GrowthAlignment.unitRowTrace, GrowthAlignment.unitRowTrace, GrowthAlignment.unitRowTrace]
  simp only [mass, ← RCLike.ofReal_mul, RCLike.ofReal_re]

omit [DecidableEq ι] in
theorem overlap_eq (J K : Finset τ) :
    RCLike.re (partialSum g u v w J * (partialSum g u v w K)ᴴ).trace =
      ∑ i ∈ J, ∑ j ∈ K, kernel g u v w i j := by
  rw [partialSum, partialSum, conjTranspose_sum, Matrix.sum_mul, trace_sum, map_sum]
  apply sum_congr rfl
  intro t _
  rw [Matrix.mul_sum, trace_sum, map_sum]
  apply sum_congr rfl
  intro j _
  simp only [
    conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul, atom_pair, ← RCLike.ofReal_mul, RCLike.ofReal_re, kernel]
  exact mul_left_comm _ _ _

omit [DecidableEq ι] in
theorem kernel_nonneg (hg : ∀ t, 0 ≤ g t) (i j : τ) : 0 ≤ kernel g u v w i j :=
  mul_nonneg (hg i) (mul_nonneg (hg j)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

omit [DecidableEq ι] in
private theorem self_norm (x : Matrix Unit ι 𝕜) : ‖x*xᴴ‖ = ‖x‖^2 := by
  have he := GrowthAlignment.unitRowTrace x
  simp only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] at he
  rw [Matrix.frobenius_norm_def, Fintype.sum_unique, Fintype.sum_unique, he, ← Real.sqrt_eq_rpow]
  simp

omit [DecidableEq ι] in
theorem kernel_diag (i : τ) : kernel g u v w i i = mass g u v w i ^ 2 := by
  simp only [kernel, mass, self_norm]
  ring

theorem norm_sq_eq (J : Finset τ) :
    ‖partialSum g u v w J‖^2 = ∑ i ∈ J, ∑ j ∈ J, kernel g u v w i j := by
  rw [← overlap_eq, square_trace, RCLike.ofReal_re]

/-- Testing a partial sum against a larger sum dominates its squared norm. -/
theorem overlap (J K : Finset τ) (hg : ∀ t, 0 ≤ g t) (h : J ⊆ K) :
    ‖partialSum g u v w J‖^2 ≤
      RCLike.re (partialSum g u v w J * (partialSum g u v w K)ᴴ).trace := by
  rw [norm_sq_eq, overlap_eq]
  exact sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg h (fun j _ _ => kernel_nonneg g u v w hg i j)

theorem diagonal (J : Finset τ) (hg : ∀ t, 0 ≤ g t) :
    ∑ i ∈ J, mass g u v w i ^ 2 ≤ ‖partialSum g u v w J‖^2 := by
  rw [norm_sq_eq]
  apply sum_le_sum
  intro i hi
  rw [← kernel_diag]
  exact single_le_sum (fun j _ => kernel_nonneg g u v w hg i j) hi

/-- The diagonal terms alone give a trace estimate at the actual size
of the retained set. No normalization of the rows is required. -/
theorem rank_bound (J : Finset τ) (hg : ∀ t, 0 ≤ g t) :
    ∑ i ∈ J, mass g u v w i ≤ Real.sqrt J.card * ‖partialSum g u v w J‖ := by
  have hc := sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (mass g u v w)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hc.trans (mul_le_mul_of_nonneg_left (diagonal g u v w J hg) (by positivity))

theorem trace_bound (J : Finset τ) (hg : ∀ t, 0 ≤ g t) :
    RCLike.re (partialSum g u v w J).trace ≤ Real.sqrt J.card * ‖partialSum g u v w J‖ := by
  rw [trace_partial]
  exact rank_bound g u v w J hg

theorem unit_bound [Fintype τ] (J : Finset τ) (hg : ∀ t, 0 ≤ g t)
    (hu : ∀ t, ‖u t‖ = 1) (hv : ∀ t, ‖v t‖ = 1) (hw : ∀ t, ‖w t‖ = 1) :
    ∑ t ∈ J, g t ≤ Real.sqrt (Fintype.card τ) * ‖partialSum g u v w J‖ := by
  have h := rank_bound g u v w J hg
  simp only [mass, hu, hv, hw, one_pow, mul_one] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_univ J))

omit [DecidableEq ι] in
/-- For compressed unit rows, the loss from a partial sum is bounded by the
three individual losses, which can be accumulated over a larger set. -/
theorem trace_loss (J K : Finset τ) (hg : ∀ t, 0 ≤ g t) (h : J ⊆ K)
    (hu : ∀ t, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (hw : ∀ t, ‖w t‖ ≤ 1) :
    (∑ t ∈ J, g t) - RCLike.re (partialSum g u v w J).trace ≤
      ∑ t ∈ K, g t * ((1-‖u t‖^2) + (1-‖v t‖^2) + (1-‖w t‖^2)) := by
  have sqle {x : Matrix Unit ι 𝕜} (hx : ‖x‖ ≤ 1) : ‖x‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2
  have loss (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
      1 - a*b ≤ (1-a) + (1-b) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [trace_partial, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun t _ _ =>
    mul_nonneg (hg t) (add_nonneg
      (add_nonneg (sub_nonneg.mpr (sqle (hu t))) (sub_nonneg.mpr (sqle (hv t))))
      (sub_nonneg.mpr (sqle (hw t))))))
  apply sum_le_sum
  intro t _
  unfold mass
  rw [← mul_one_sub, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hg t)
  have hab : ‖u t‖^2 * ‖v t‖^2 ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg _) (sqle (hv t))).trans (sqle (hu t))
  exact (loss _ _ hab (sqle (hw t))).trans
    (add_le_add_left (loss _ _ (sqle (hu t)) (sqle (hv t))) _)

#print axioms atom_pair
#print axioms overlap
#print axioms diagonal
#print axioms rank_bound
#print axioms trace_bound
#print axioms unit_bound
#print axioms trace_loss
end
end GrowthOverlap
