import GrowthVolumeScore

/-! The covariance of normalized columns has trace one. Its log-volume
deficit is nonnegative, with equality at the uniform spectrum. -/
namespace GrowthVolumeLaw
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (A : τ → Matrix ι ι ℂ) (w : τ → ℝ)

def inverse (p : τ → ℝ) (t : τ) : ℝ := p t / ‖A t‖^2

def loss (p : τ → ℝ) := -score A (inverse A p) - 2*log n

theorem trace {p : τ → ℝ} (hp : ∑ t, p t = 1) (hq : ∀ t, 0 ≤ p t)
    (hs : ∀ t, 0 < p t → 0 < ‖A t‖) :
    (gram A (inverse A p)).trace.re = 1 := by
  let X := GrowthFrame.X (inverse A p) A
  have he (t : τ) : ∑ i, ‖X i t‖^2 = p t := by
    have hu : 0 ≤ inverse A p t := div_nonneg (hq t) (sq_nonneg _)
    simp only [X,GrowthFrame.X,Matrix.of_apply,norm_mul,RCLike.norm_ofReal,
      abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hu,← mul_sum,
      Fintype.sum_prod_type,← GrowthAlignment.rowSquare]
    rcases (hq t).eq_or_lt with h|h
    · simp [inverse,← h]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (hs t h).ne')
  calc
    _ = ∑ i, ∑ t, ‖X i t‖^2 := by
      simp only [Matrix.trace,Complex.re_sum,diag_apply]
      exact sum_congr rfl fun i _ => GrowthChord.diag_row X i
    _ = 1 := by rw [sum_comm]; simp_rw [he]; exact hp

theorem nonnegative (hn : 0 < n) {p : τ → ℝ} (hp : ∑ t, p t = 1) (hq : ∀ t, 0 ≤ p t)
    (hs : ∀ t, 0 < p t → 0 < ‖A t‖) (hd : 0 < vol A (inverse A p)) :
    0 ≤ loss A p := by
  let G := gram A (inverse A p)
  have hg : G.PosSemidef := posSemidef_self_mul_conjTranspose _
  let f := hg.isHermitian.eigenvalues
  have hdet : vol A (inverse A p) = ∏ i, f i := by
    change ‖G.det‖ = _
    rw [hg.isHermitian.det_eq_prod_eigenvalues,norm_prod]
    refine prod_congr rfl fun i _ => ?_
    exact (RCLike.norm_ofReal _).trans (abs_of_nonneg (hg.eigenvalues_nonneg i))
  have hf (i) : 0 < f i := by
    refine lt_of_le_of_ne (hg.eigenvalues_nonneg i) ?_
    intro h
    exact hd.ne' (hdet.trans (prod_eq_zero (mem_univ i) h.symm))
  have ht : ∑ i, f i = 1 := by
    have hh : G.trace.re = 1 := trace A hp hq hs
    rw [hg.isHermitian.trace_eq_sum_eigenvalues] at hh
    simpa only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_sum,Complex.ofReal_re] using hh
  have hh (i : I) : 2 * log n + log (f i) ≤ n^2 * f i - 1 := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (pow_pos hn 2) (hf i))
    rwa [log_mul (pow_pos hn 2).ne' (hf i).ne',log_pow,Nat.cast_ofNat] at h
  have hl := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum _ _ (n^2),ht,sum_const,sum_const] at hl
  simp only [card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at hl
  rw [loss,score,hdet,log_prod (fun i _ => (hf i).ne'),← neg_div,sub_nonneg,
    le_div_iff₀ (by positivity)]
  linarith

#print axioms trace
#print axioms nonnegative

end
end GrowthVolumeLaw
