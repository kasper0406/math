import GrowthBasisDual

/-! A test of the cost of retaining selected products when arbitrary
other products are allowed in the formula. -/
namespace GrowthOrbit
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

open GrowthBasis.Dual
variable {K T U : Type} [Fintype K] [Fintype T] [Fintype U]
local notation "M" => Matrix (K × K × K) (K × K × K) ℂ
local notation "L" => Matrix K K ℂ
local notation "r" => (Fintype.card T:ℝ)
variable {D E H : T → Matrix K K ℂ} {μ b : ℝ}

def probe (D E H : T → L) := ∑ t, term (D t) (E t) (H t)

theorem elementary [DecidableEq K] (hD : Frame D μ b) (hE : Frame E μ b) (hH : Frame H μ b) :
    Complex.re ((probe D E H)ᴴ * 1).trace ≤ r := by
  rw [Matrix.mul_one,trace_conjTranspose,probe,trace_sum]
  simp only [Complex.star_def,Complex.conj_re,Complex.re_sum]
  suffices ∀ t, Complex.re (term (D t) (E t) (H t)).trace ≤ 1 by
    simpa using sum_le_sum (s:=univ) (fun t _ => this t)
  intro t
  refine (GrowthCut.tri (D t) (E t) (H t)).trans ?_
  have hd := hD.unit t
  have he := hE.unit t
  have hh := hH.unit t
  simpa only [one_mul] using mul_le_mul (mul_le_mul hd he (norm_nonneg _) zero_le_one)
    hh (norm_nonneg _) (by norm_num)

/-- Each column is tested in its own dictionary as well as against the others. -/
structure Hit (D : T → L) (A : L) (t : T) (μ a : ℝ) : Prop where
  own : ((D t)ᴴ * A).trace = (a:ℂ)
  other : ∀ s, s ≠ t → ‖((D s)ᴴ * A).trace‖ ≤ μ

theorem hit {A B C : L} {t : T} {a : ℝ}
    (hu : 0 ≤ μ) (ha : Hit D A t μ a) (hb : Hit E B t μ a) (hc : Hit H C t μ a) :
    a^3-r*μ^3 ≤ Complex.re ((probe D E H)ᴴ * term A B C).trace := by
  classical
  rw [probe,conjTranspose_sum,Matrix.sum_mul,trace_sum,Complex.re_sum]
  have hs (s : T) : (if s=t then a^3 else 0) - μ^3 ≤
      Complex.re ((term (D s) (E s) (H s))ᴴ * term A B C).trace := by
    rw [pairing]
    by_cases h : s=t
    · subst s
      rw [ite_eq_left rfl, ha.own,hb.own,hc.own,← Complex.ofReal_mul,← Complex.ofReal_mul]
      simp only [Complex.ofReal_re]
      rw [show a^3=a*(a*a) by ring]
      exact sub_le_self _ (by positivity)
    rw [ite_eq_right h,zero_sub]
    refine le_trans ?_ (abs_le.mp (Complex.abs_re_le_norm _)).1
    rw [neg_le_neg_iff,norm_mul,norm_mul,show μ^3=μ*(μ*μ) by ring]
    exact mul_le_mul (ha.other s h)
      (mul_le_mul (hb.other s h) (hc.other s h) (norm_nonneg _) hu) (by positivity) hu
  simpa only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
    using sum_le_sum (s:=univ) (fun s _ => hs s)

#print axioms elementary
#print axioms hit
end
end GrowthOrbit
