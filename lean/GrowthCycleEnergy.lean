import GrowthTurnExcess

/-! A trace inequality for arbitrary formulas. The second moment lives
on individual cyclic products. Its excess over the target trace requires
a skew-Hermitian component or cancellation across different terms. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]


theorem gain_cost (A B C : Matrix ι ι 𝕜) :
    ∑ i, max 0 (gain A B C i) / sigma A i ≤ growth A B C := by
  let d := fun i => if 0 < gain A B C i then (sigma A i)⁻¹ else 0
  have hd (i : ι) : (d i*sigma A i)^2 ≤ 1 := by
    unfold d
    split
    · by_cases hi : sigma A i = 0
      · simp [hi]
      · simp [inv_mul_cancel₀ hi]
    · simp
  refine le_trans (sum_le_sum fun i _ => ?_) (adjust_trace A B C d hd)
  unfold d
  split
  · next h => rw [max_eq_right h.le,mul_comm,← div_eq_mul_inv]
  · next h => simp [max_eq_left (le_of_not_gt h)]

theorem gain_diag (A B C : Matrix ι ι 𝕜) (i : ι) :
    gain A B C i = RCLike.re (((Q A)ᴴ * (B*C*A) * Q A) i i) := by
  have he (j : ι) : (A * Q A) j i = (‖A‖ : 𝕜)*a A i () j := by
    simp only [a,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc,restore]
  rw [gain,← RCLike.re_ofReal_mul,Matrix.mul_assoc (Q A)ᴴ,Matrix.mul_assoc (B*C),
    Matrix.mul_apply]
  have hu (x : ι) : (B*C*(A * Q A)) x i =
      ∑ j, (B*C) x j * ((‖A‖ : 𝕜)*a A i () j) := by rw [Matrix.mul_apply]; simp_rw [he]
  have hv (x : ι) : (outer (a A i) (c A i) * (B*C)) x x =
      ∑ j, (a A i () x * (Q A)ᴴ i j) * (B*C) j x := Matrix.mul_apply
  simp only [hu,Matrix.trace,diag_apply,hv,Finset.mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gain_square (A B C : Matrix ι ι 𝕜) :
    ∑ i, (max 0 (gain A B C i))^2 ≤ ‖B*C*A‖^2 := by
  rw [← rotate_norm A _ A,GrowthAlignment.rowSquare]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun j => ‖((Q A)ᴴ * (B*C*A) * Q A) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [gain_diag]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) (RCLike.re_le_norm _)) 2

private theorem interpolate {I : Type*} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, y i=0 → x i=0) :
    (∑ i, x i)^4 ≤ (∑ i, x i/y i)^2 * ((∑ i, x i^2) * ∑ i, y i^2) := by
  have he (i : I) : Real.sqrt (x i/y i) * Real.sqrt (x i*y i) = x i := by
    by_cases h : y i = 0
    · simp [hz i h]
    rw [← Real.sqrt_mul (div_nonneg (hx i) (hy i)),
      show x i/y i * (x i*y i) = x i^2 by field_simp, Real.sqrt_sq (hx i)]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i/y i))
    (fun i => Real.sqrt (x i*y i))
  have hdiv (i : I) := div_nonneg (hx i) (hy i)
  have hmul (i : I) := mul_nonneg (hx i) (hy i)
  simp only [he, Real.sq_sqrt (hdiv _),Real.sq_sqrt (hmul _)] at hc
  have h1 := pow_le_pow_left₀ (sq_nonneg _) hc 2
  rw [mul_pow,← pow_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ x y) (sq_nonneg _))

variable (A B C : τ → Matrix ι ι 𝕜)

set_option maxHeartbeats 800000 in
/-- Every exact formula has large total squared norm in its cyclic products. -/
theorem cycle_energy (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Fintype.card ι : ℝ)^12 ≤ (∑ t, weights A B C t)^2 *
      ((∑ t, ‖B t * C t * A t‖^2) * Fintype.card τ) := by
  let x (p : τ × ι) := max 0 (gain (A p.1) (B p.1) (C p.1) p.2)
  let y (p : τ × ι) := sigma (A p.1) p.2
  have hz (p) (hp : y p = 0) : x p = 0 := by
    have hu := score_zero (A p.1) (B p.1) (C p.1) p.2 hp
    change min 1 (x p) = 0 at hu
    exact (min_eq_right (show x p ≤ 1 by
      by_contra! hh
      rw [min_eq_left hh.le] at hu
      exact one_ne_zero hu)).symm.trans hu
  have h := interpolate x y (fun _ => le_max_left _ _) (fun _ => sigma_nonneg _ _) hz
  have hsum : (Fintype.card ι : ℝ)^3 ≤ ∑ p, x p := by
    have ht := congrArg (fun Z => RCLike.re Z.trace) (resolution A B C
      (fun t => a (A t)) (fun t => c (A t)) hid (fun t => expansion (A t)))
    simp only [Matrix.trace_sum,map_sum,signed_mass,trace_one,RCLike.natCast_re] at ht
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul] at ht
    rw [show (Fintype.card ι : ℝ)^3 = _ from (by
      ring : (Fintype.card ι : ℝ)^3 = Fintype.card ι * ((Fintype.card ι:ℝ)*Fintype.card ι)),← ht]
    exact sum_le_sum fun p _ => le_max_right 0 (gain (A p.1) (B p.1) (C p.1) p.2)
  have hx : (∑ p, x p/y p) ≤ ∑ t, weights A B C t := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun t _ => gain_cost (A t) (B t) (C t)
  have hu : (∑ p, x p^2) ≤ ∑ t, ‖B t*C t*A t‖^2 := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun t _ => gain_square (A t) (B t) (C t)
  have hv : (∑ p, y p^2) ≤ (Fintype.card τ : ℝ) := by
    rw [Fintype.sum_prod_type]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) (fun t _ => sigma_sum (A t))
  have ha := pow_le_pow_left₀ (by positivity) hsum 4
  rw [← pow_mul] at ha
  have hn : 0 ≤ ∑ p, x p / y p := sum_nonneg fun p _ =>
    div_nonneg (le_max_left _ _) (sigma_nonneg (A p.1) p.2)
  exact (ha.trans h).trans (mul_le_mul (pow_le_pow_left₀ hn hx 2)
    (mul_le_mul hu hv (by positivity) (by positivity)) (by positivity) (by positivity))

end
end GrowthTurn
