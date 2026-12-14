import GrowthVolumeWhite

/-! A determinant-price bound for each of the three legs.
Weights can be zero away from the support of the probability law. -/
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

def score : ℝ := Real.log (vol A w) / n^2

theorem normalized (hn : 0 < n) (hw : ∀ t, 0 ≤ w t) (hd : 0 < vol A w) :
    ∃ L : U, ‖L.det‖ = 1 ∧ ∑ t, w t * length A L t^2 = n^2 * exp (score A w) := by
  obtain ⟨Q,hq,he⟩ := whiten A w hw hd
  let r := score A w / 2
  have hh : exp (2*r) = exp (score A w) := by unfold r; congr 1; ring
  refine ⟨(exp r : ℂ) • Q,?_,?_⟩
  · rw [det_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
      ← Real.exp_nat_mul,Fintype.card_prod,Nat.cast_mul]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq (exp _),← Real.exp_add,show n*n*r+n*n*r=log (vol A w) by
      unfold r score; field_simp; ring,Real.exp_log hd,mul_comm,hq,one_pow]
  calc
    _ = ∑ t, w t * length A Q t^2 * exp (score A w) := by
      refine sum_congr rfl fun t _ => ?_
      rw [length,Matrix.smul_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
        mul_pow,sq (exp _),← Real.exp_add,← two_mul,hh,length]
      ring
    _ = _ := by rw [← sum_mul,he]

def price (p : τ → ℝ) : ℝ := ∑ t, p t * log (w t)

theorem leg (hn : 0 < n) (hw : ∀ t, 0 ≤ w t) (hd : 0 < vol A w)
    (p : τ → ℝ) (hp : ∑ t, p t = 1) (hp' : ∀ t, 0 ≤ p t)
    (hs : ∀ t, 0 < p t → 0 < w t) :
    ∃ L : U, ‖L.det‖ = 1 ∧ ((∀ t, 0 < p t → 0 < length A L t) →
      entropy p + price w p + 2 * ∑ t, p t * log (length A L t) ≤
        2*log n + score A w) := by
  obtain ⟨L,hL,h⟩ := normalized A w hn hw hd
  refine ⟨L,hL,fun hl => ?_⟩
  have he (t) : p t * log (w t * length A L t^2) = p t * log (w t)
      + 2 * (p t * log (length A L t)) := by
    rcases (hp' t).eq_or_lt with ht|ht
    · simp [← ht]
    rw [log_mul (hs t ht).ne' (pow_ne_zero _ (hl t ht).ne'),log_pow]
    push_cast
    ring
  have hh := GrowthFraction.upper (g:=fun t => w t * length A L t^2) hp hp'
    (fun t => mul_nonneg (hw t) (sq_nonneg _))
    (fun t ht => mul_pos (hs t ht) (pow_pos (hl t ht) _))
  simp only [he,sum_add_distrib,← mul_sum,h,log_mul (pow_ne_zero 2 hn.ne') (exp_pos _).ne',
    log_pow,Real.log_exp,Nat.cast_ofNat] at hh
  rwa [add_assoc (entropy p)]

#print axioms normalized
#print axioms leg

end
end GrowthVolumeLaw
