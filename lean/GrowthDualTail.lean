import GrowthDualExact

/-! A signed spectral test allowing a weighted exceptional set. -/
namespace GrowthDual
open Matrix GrowthExact Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ]

omit [DecidableEq ι] in
/-- Charge only the part of the positive tail above a chosen cutoff. -/
theorem signed_tail (X : Matrix ι τ 𝕜) (T : Matrix ι Unit 𝕜)
    (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) (h : X*coeff 𝕜 g = T)
    (hb : ∀ t, ‖(Xᴴ*T) t ()‖ ≤ 1) (s : ℝ) (hs : 0 < s) (m : ℝ) :
    ‖T‖^2 - Fintype.card τ / s ≤ (∑ t, g t) * m +
      ∑ t, g t * max (RCLike.re ((small X s * (Xᴴ*T)) t ()) - m) 0 := by
  let y := coeff 𝕜 g - small X s * coeff 𝕜 g
  obtain ⟨hy,_,he⟩ := discarded X _ T h hb s hs
  have he' := dual_identity X _ T h y
  unfold y at he'
  rw [he] at he'
  have hu := pairing y _ 1 hb
  let b := small X s * (Xᴴ*T)
  have hc : RCLike.re ((coeff 𝕜 g)ᴴ*b).trace ≤ (∑ t, g t)*m +
      ∑ t, g t * max (RCLike.re (b t ()) - m) 0 := by
    simp only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply, Matrix.mul_apply,
      map_sum,conjTranspose_apply,coeff,Matrix.of_apply,RCLike.star_def,RCLike.conj_ofReal,
      RCLike.re_ofReal_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hg t)
    linarith only [le_max_left (RCLike.re (b t ()) - m) 0]
  unfold b at hc
  unfold y at hu
  linarith only [he',hu,hy,hc]

variable (A B C : τ → Matrix ι ι 𝕜)

/-- A sufficient criterion tolerant of a few exceptional labels, including
large positive correlations when their weighted total is small. -/
theorem penalty_tail (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (R L : ℝ) (hR : (Fintype.card τ : ℝ) ≤ R) (hr : 0 < R) (hl : 0 < L)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hm : ∑ t, weights A B C t * max
      (RCLike.re (filtered A B C (2*R/(Fintype.card ι : ℝ)^3) t ()) - 1/L) 0 ≤
      (Fintype.card ι : ℝ)^3/4) :
    (Fintype.card ι : ℝ)^3 * L ≤ 4 * ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
  let s := 2*R/(Fintype.card ι : ℝ)^3
  have hs : 0 < s := by unfold s; positivity
  have he := signed_tail _ _ _ (weights_nonneg A B C) (represent A B C hid)
    (response_le A B C) s hs (1/L)
  rw [target_norm,← mul_div_assoc,mul_one] at he
  have hh : (Fintype.card τ : ℝ) / s ≤ (Fintype.card ι : ℝ)^3 / 2 := by
    refine (div_le_div_of_nonneg_right hR hs.le).trans_eq ?_
    unfold s
    rw [div_div_eq_mul_div]
    field_simp
  have e : (Fintype.card ι : ℝ)^3/4 ≤ (∑ t, weights A B C t) / L := by
    unfold filtered response at hm
    unfold s at he hh
    linarith only [he,hm,hh]
  rw [le_div_iff₀ hl] at e
  unfold weights growth at e
  linarith only [e]

#print axioms signed_tail
#print axioms penalty_tail
end
end GrowthDual
