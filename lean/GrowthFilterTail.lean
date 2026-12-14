import GrowthFilterCover

/-! Average change of log cost with a weighted exceptional set. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact GrowthJoint.Fejer Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N : Matrix (ι × ι) (ι × ι) ℂ)
  (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)

local notation "g" => (fun t => growth (A t) (B t) (C t))
variable {σ : Type} [Fintype σ] (w : σ → ℝ)
  (hw : ∀ s, 0 ≤ w s) (hu : ∑ s, w s = 1)
  (f : σ → τ → ℝ) (hf : ∀ s, Test A B C (f s))

include hid hw hu hf in
theorem weighted (hn : 0 < n) :
    n^3 ≤ ∑ t, g t * exp (-(∑ s, w s * f s t)) := by
  obtain ⟨q,hq⟩ := universal A B C hid hn
  have ho := (hq.2.2 1 1 1 (by simp) (by simp) (by simp)).1
  simp only [original] at ho
  have hl := sum_le_sum (s:=univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (penalty A B C hq (hf s)) (hw s))
  rw [← sum_mul,hu,one_mul] at hl
  simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul,mul_sum] at hl
  let r (t) := g t * exp (-(∑ s, w s * f s t))
  have hr (t) : 0 ≤ r t := by unfold r growth; positivity
  have hs (t) (h : 0 < q t) : 0 < r t := mul_pos (ho t h) (exp_pos _)
  have he (t) : q t * log (r t) = q t * log (g t) - ∑ s, w s * (q t * f s t) := by
    rcases (hq.2.1 t).eq_or_lt with h|h
    · simp [← h]
    unfold r
    rw [log_mul (ho t h).ne' (exp_pos _).ne',Real.log_exp,← sub_eq_add_neg,
      mul_sub,mul_sum]
    simp_rw [mul_left_comm (q t) (w _)]
  have he' : log (n^3) ≤ GrowthFraction.entropy q + ∑ t, q t * log (r t) := by
    simp only [he,sum_sub_distrib]
    rw [sum_comm (f:=fun (t : τ) (s : σ) => w s * (q t * f s t))]
    linarith
  have hpos : 0 < ∑ t, r t := by
    by_contra! h
    have hh := (sum_eq_zero_iff_of_nonneg (fun t _ => hr t)).mp
      (le_antisymm h (sum_nonneg fun t _ => hr t))
    have hz : ∑ t, q t = 0 := sum_eq_zero fun t ht =>
      le_antisymm (not_lt.mp (fun h => (hs t h).ne' (hh t ht))) (hq.2.1 t)
    exact one_ne_zero (hq.1.symm.trans hz)
  exact (Real.log_le_log_iff (by positivity : 0 < n^3) hpos).mp
    (he'.trans (GrowthFraction.upper hq.1 hq.2.1 hr hs))

include hid hw hu hf in
theorem exceptional (hn : 0 < n) (d : ℝ) (e : τ → ℝ)
    (he : ∀ t, g t * exp (d - ∑ s, w s * f s t) ≤ g t + e t) :
    n^3 * exp d ≤ (∑ t, g t) + ∑ t, e t := by
  rw [← sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right (weighted A B C hid w hw hu f hf hn)
    (exp_pos d).le)
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [mul_assoc,← Real.exp_add,add_comm,← sub_eq_add_neg]
  exact he t

#print axioms weighted
#print axioms exceptional

end
end GrowthFilter
