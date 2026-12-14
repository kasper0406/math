import GrowthOrbitFrontier

/-! A finite specialization at the nine-fourths count. -/
namespace GrowthOrbit
noncomputable section

theorem rate {k g : ℝ} (hk : 2 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ u : ℝ, 0 < u → 2*(1/k^12) ≤ u^2 →
      2*(k^12)^3 * ((1-1/k^12)^3 - 2*k^3/k^12) ≤ factor (k^12) (k^3) u * g) :
    2*(k^12)^3 * (1-105/k^2) ≤ g := by
  have hk' : 0 < k := by linarith
  let t := 1/k
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ 1/2 := by unfold t;gcongr
  have h2 : t^2 ≤ 1/4 := by nlinarith
  have h3 : t ≤ 1 := by linarith
  have he (i : ℕ) : 1/k^i = t^i := by simp [t]
  have hu : 2*(1/k^12) ≤ (t^2)^2 := by
    rw [he,← pow_mul,show (2:ℕ)*2=4 by decide]
    have h4 : t^8 ≤ 1/4 := (pow_le_pow_of_le_one ht.le h3 (by decide : 2 ≤ 8)).trans h2
    rw [show (12:ℕ)=4+8 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (t^2)),sq_nonneg (t^2)]
  have hs : Real.sqrt (1/k^12) = t^6 := by
    rw [he,show (12:ℕ) = 6*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  have hf : factor (k^12) (k^3) (t^2) ≤ 1+100*t^2 := by
    rw [factor,stretch,hs,show 6/(t^2)^2 * t^6 = 6*t^2 by field_simp,
      show 3*(6/(t^2)^2)*t^6 = 18*t^2 by field_simp;norm_num,show t^6*k^3=t^3 by unfold t;field_simp]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t),mul_le_mul_of_nonneg_left h2 (sq_nonneg (t^2)),
      sq_nonneg t]
  have hl : 1-5*t^2 ≤ (1-1/k^12)^3 - 2*k^3/k^12 := by
    rw [he,show 2*k^3/k^12=2*t^9 by unfold t;field_simp]
    have hx : t^12 ≤ t^2 := pow_le_pow_of_le_one ht.le h3 (by decide)
    have hy : t^9 ≤ t^2 := pow_le_pow_of_le_one ht.le h3 (by decide)
    linarith only [hx,hy,mul_le_mul_of_nonneg_left (hx.trans h2) (sq_nonneg (t^12)),
      sq_nonneg (t^12)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+100*t^2 by positivity)
  have he' : 105/k^2 = 105*t^2 := by unfold t;field_simp
  rw [he']
  refine le_trans ?_ ((hp _ (sq_pos_of_pos ht) hu).trans (mul_le_mul_of_nonneg_right hf hg))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (by nlinarith only [sq_nonneg (t^2)]) hl)
    (by positivity)

#print axioms rate
end
end GrowthOrbit
