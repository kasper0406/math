import GrowthExact

/-! A rank-one projection selected by averaging rows, without a singular
value decomposition. All matrix norms in this file are Frobenius norms. -/
namespace GrowthAlignment
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cycle_bound (A B C : Matrix ι ι 𝕜) (hb : ‖B‖ = 1) :
    1 - ‖C*A‖^2 ≤ 2 * (1 - RCLike.re (A * (B*C)).trace) := by
  have he := congrArg RCLike.re (GrowthExact.square_trace (B - (C*A)ᴴ))
  rw [conjTranspose_sub, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, GrowthExact.square_trace, hb,
    ← conjTranspose_mul, trace_conjTranspose, trace_mul_comm (C*A)ᴴ, GrowthExact.square_trace] at he
  simp [RCLike.star_def] at he
  rw [trace_mul_cycle',trace_mul_cycle']
  linarith [sq_nonneg ‖B - Aᴴ * Cᴴ‖]

omit [DecidableEq ι] in
theorem rowSquare {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J 𝕜) :
    ‖M‖^2 = ∑ i, ∑ j, ‖M i j‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

omit [DecidableEq ι] in
theorem unitRowTrace (r : Matrix Unit ι 𝕜) :
    (r * rᴴ).trace = ((‖r‖^2 : ℝ) : 𝕜) := by
  rw [rowSquare]
  simp [Matrix.trace, Matrix.mul_apply, RCLike.star_def, RCLike.mul_conj]

private def takeRow (C : Matrix ι ι 𝕜) (i : ι) : Matrix Unit ι 𝕜 :=
  C.submatrix (fun _ => i) id

private theorem sum_rows (C : Matrix ι ι 𝕜) :
    ∑ i, ‖takeRow C i‖^2 = ‖C‖^2 := by
  simp only [rowSquare, Fintype.sum_unique, takeRow, Matrix.submatrix_apply, id_eq]

/-- Select a direction retaining at least the weighted mean row energy. -/
theorem selectRow (A C : Matrix ι ι 𝕜) (hc : ‖C‖ = 1) :
    ∃ r : Matrix Unit ι 𝕜, ‖r‖ = 1 ∧ ‖C*A‖^2 ≤ ‖r*A‖^2 := by
  have hp : ∃ i, takeRow C i ≠ 0 := by
    by_contra! h
    have hu := sum_rows C
    simp [h,hc] at hu
  obtain ⟨i,hi⟩ := hp
  have hx : ∃ j, takeRow C j ≠ 0 ∧ ‖C*A‖^2 * ‖takeRow C j‖^2 ≤ ‖takeRow C j*A‖^2 := by
    by_contra! h
    have hh : ∑ j, ‖takeRow C j * A‖^2 < ∑ j, ‖C*A‖^2 * ‖takeRow C j‖^2 := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,h i hi⟩
      intro j _
      by_cases hj : takeRow C j = 0
      · simp [hj]
      · exact (h j hj).le
    have hrow (j : ι) : takeRow C j * A = takeRow (C*A) j := by
      ext k l
      simp [takeRow, Matrix.mul_apply]
    simp only [hrow, sum_rows, ← mul_sum, hc, one_pow, mul_one, lt_self_iff_false] at hh
  obtain ⟨j,hj,h⟩ := hx
  let r := takeRow C j
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr hj
  refine ⟨(‖r‖ : 𝕜)⁻¹ • r, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  · rw [Matrix.smul_mul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hr.le,
      inv_mul_eq_div, div_pow]
    exact (le_div_iff₀ (by positivity)).mpr h

omit [DecidableEq ι] in
theorem rowProjection (r : Matrix Unit ι 𝕜) (hr : ‖r‖ = 1) :
    (rᴴ*r)ᴴ = rᴴ*r ∧ (rᴴ*r)*(rᴴ*r) = rᴴ*r ∧ (rᴴ*r).trace = 1 := by
  have ht := unitRowTrace r
  rw [hr, one_pow, RCLike.ofReal_one] at ht
  have hu : r*rᴴ = 1 := by
    ext i j
    cases i
    cases j
    rw [Matrix.one_apply_eq]
    simpa only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] using ht
  refine ⟨by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_, ?_⟩
  · rw [Matrix.mul_assoc rᴴ r, ← Matrix.mul_assoc r rᴴ, hu, Matrix.one_mul]
  · rwa [trace_mul_comm]

theorem residual (A : Matrix ι ι 𝕜) (r : Matrix Unit ι 𝕜) (hr : ‖r‖ = 1) :
    ‖A - (rᴴ*r)*A‖^2 = ‖A‖^2 - ‖r*A‖^2 := by
  obtain ⟨hs,hi,_⟩ := rowProjection r hr
  let P := rᴴ*r
  have hx : (P*A)*(Aᴴ*P) = P*(A*Aᴴ)*P := by simp only [Matrix.mul_assoc]
  have hy : (P*(A*Aᴴ)*P).trace = (P*(A*Aᴴ)).trace := by
    rw [trace_mul_cycle, show P * P = P from hi]
  have hz : (P*(A*Aᴴ)).trace = ((r*A)*(r*A)ᴴ).trace := by
    unfold P
    rw [conjTranspose_mul, Matrix.mul_assoc rᴴ r, trace_mul_comm rᴴ,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hu := GrowthExact.square_trace (A - P*A)
  have he : Pᴴ = P := hs
  rw [conjTranspose_sub, conjTranspose_mul, he, Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      hx,hy, Matrix.mul_assoc P A Aᴴ, sub_self, sub_zero, ← Matrix.mul_assoc A Aᴴ P,
      trace_mul_comm (A*Aᴴ) P,hz, GrowthExact.square_trace,unitRowTrace] at hu
  have hv := congrArg RCLike.re hu
  simpa only [map_sub, RCLike.ofReal_re] using hv.symm

/-- A unit row exhibiting the left support estimate, before naming its projection. -/
theorem alignmentRow (A B C : Matrix ι ι 𝕜)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1) :
    ∃ r : Matrix Unit ι 𝕜, ‖r‖ = 1 ∧
      ‖A - (rᴴ*r)*A‖^2 ≤ 2 * (1 - RCLike.re (A * (B*C)).trace) := by
  obtain ⟨r, hr, h⟩ := selectRow A C hc
  refine ⟨r,hr,?_⟩
  rw [residual A r hr, ha, one_pow]
  exact (sub_le_sub_left h _).trans (cycle_bound A B C hb)

/-- There is a Hermitian projection of trace one retaining all but twice
the trace deficit of the squared Frobenius mass on the first leg. -/
theorem alignment (A B C : Matrix ι ι 𝕜)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1) :
    ∃ P : Matrix ι ι 𝕜, Pᴴ = P ∧ P*P = P ∧ P.trace = 1 ∧
      ‖A - P*A‖^2 ≤ 2 * (1 - RCLike.re (A * (B*C)).trace) := by
  obtain ⟨r,hr,h⟩ := alignmentRow A B C ha hb hc
  obtain ⟨hs,hi,ht⟩ := rowProjection r hr
  exact ⟨rᴴ*r,hs,hi,ht,h⟩

#print axioms selectRow
#print axioms residual
#print axioms alignmentRow
#print axioms alignment
end
end GrowthAlignment
