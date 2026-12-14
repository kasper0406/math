import GrowthRouteAll
import GrowthRouteMixedPhase

/-! A mixed-interpolation obstruction for arbitrary complex batches of
the original Fourier separation map. All coordinates use one radix. -/
namespace GrowthRoute.Mixed
open Matrix Finset GrowthShared
open GrowthRoute.Digits (Coord Free radix encode encode_inj digit read_digit filler filler_sq rot rot_apply rot_le)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {q d b : ℕ} [NeZero d] [NeZero b]


variable {τ β ρ : Type} [Fintype τ] [Fintype β] [Fintype ρ]

def kernel (d : ℕ) [NeZero d] (z : τ → Phase q) (g : τ → ℂ) :
    Matrix (Free q d) (Free q d) ℂ :=
  (Direct.mix (radix q d) (main ∘ z) g).submatrix encode encode

theorem kernel_rank (z : τ → Phase q) (g : τ → ℂ) :
    (kernel d z g).rank ≤ Fintype.card τ :=
  (Matrix.rank_submatrix_le _ _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

theorem kernel_diag (z : τ → Phase q) (hz : ∀ t l, ‖main (z t) l‖ = 1)
    (g : τ → ℂ) (x : Free q d) :
    kernel d z g x x = ‖∑ t, g t‖ := by
  rw [kernel,submatrix_apply,Direct.mix_entry]
  have he (t : τ) : Direct.phase ((main ∘ z) t) (encode x) *
      star (Direct.phase ((main ∘ z) t) (encode x)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Function.comp_apply,Direct.phase_unit _ (hz t)]
    norm_num
  simp only [he,mul_one,rot_apply]

abbrev Output (q b : ℕ) := Direct.Output (q+1+4) (4*b)

theorem one (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : τ → Phase q) (hz : ∀ t l, ‖main (z t) l‖ = 1)
    (s g : τ → ℂ) (w : ρ → Output q b)
    (hv : ∀ h p, entry w h p = ∑ t, g t * Direct.coeff (z t) (s t) h p) :
    (d:ℝ)^(5*q) * ‖∑ t, g t‖^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*(growth w)^2 := by
  have he := all_match (probe hb) covered (Fintype.card τ) (by positivity)
    _ (norm_nonneg _) _ (Nat.cast_le.mpr (kernel_rank (d:=d) z g)) (kernel_diag z hz g) w
  have hu : ∀ c a x y, y ∈ fullMask c x → ∀ u,
      ‖kernel d z g x y‖ ≤ ‖entry w (lab c a) (pt c a x y u)‖ := by
    intro c a x y hy u
    rw [hv,kernel,submatrix_apply,Direct.mix_entry,norm_mul]
    simp only [coeff_test hb c a x y hy u _ (hz _) _,Function.comp_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (rot_le _)
  have ht := he hu
  simp only [Free,Coord,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at ht
  convert ht using 1
  ring

/-- Each complex-weighted batch may mix arbitrary interpolation points
and recompile the matched outputs using any number of simple tensors.
The bound applies to the sum of the growth costs of these decompositions. -/
theorem openai (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (hm : ∑ i, ∑ t, g i t = 1)
    (w : β → ρ → Output q b)
    (hv : ∀ i h p, entry (w i) h p = ∑ t, g i t * Direct.coeff (z i t) (s i t) h p) :
    (d:ℝ)^(5*q) ≤ ((q:ℝ)+1)*Fintype.card τ*(∑ i, growth (w i))^2 := by
  have hs : (1:ℝ) ≤ ∑ i, ‖∑ t, g i t‖ := by
    simpa [hm] using norm_sum_le univ (fun i => ∑ t, g i t)
  have he := sum_squared (a := (d:ℝ)^(5*q)) (b := ((q:ℝ)+1)*Fintype.card τ)
    (by positivity) (by positivity)
    (fun i => ‖∑ t, g i t‖) (fun i => growth (w i)) (fun _ => growth_nn _)
    (fun i => one hb _ (hz i) (s i) _ _ (hv i))
  simpa only [one_pow,mul_one] using (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ zero_le_one hs 2) (show 0 ≤ (d:ℝ)^(5*q) by positivity)).trans he

/-- Tradeoff relative to the elementary cost M². Even one correctly
normalized diagonal entry suffices for the total-weight condition.
Here M = (4b)^(q+5) and 4b ≤ c*d. -/
theorem budget (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b)
    (hv : ∀ i h p, entry (w i) h p = ∑ t, g i t * Direct.coeff (z i t) (s i t) h p)
    (h k : Label q b) (ht : ∑ i, entry (w i) h (h,k,k) = 1)
    (c L : ℝ) (hc : 4*(b:ℝ) ≤ c*d) (hc' : 0 ≤ c)
    (hg : (∑ i, growth (w i)) ≤ L * ((4*(b:ℝ))^(q+5))^2) :
    (4*(b:ℝ))^(q+5) ≤ ((q:ℝ)+1) * (c^q*(4*(b:ℝ))^5)^5 * Fintype.card τ * L^2 := by
  have hm : ∑ i, ∑ t, g i t = 1 := by
    simpa only [hv,Direct.coeff,Direct.degree,Direct.freq,sub_self,mul_zero,add_zero,
      zero_pow (show 2 ≠ 0 by decide),sum_const_zero,zpow_zero,prod_const_one,mul_one] using ht
  have h0 := openai hb z hz s g hm w hv
  let M := (4*(b:ℝ))^(q+5)
  let T := c^q*(4*(b:ℝ))^5
  let K := ((q:ℝ)+1)*Fintype.card τ
  have ht0 : 0 ≤ T := by unfold T; positivity
  have hm0 : 0 < M := by
    have := NeZero.pos b
    unfold M
    positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have he : M ≤ T*d^q := by
    unfold M T
    rw [pow_add]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc q)
      (show 0 ≤ (4*(b:ℝ))^5 by positivity)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  have he' : (d:ℝ)^(5*q) ≤ K * (L * M^2)^2 :=
    h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ => growth_nn _) hg 2) hk)
  apply le_of_mul_le_mul_right _ (pow_pos hm0 4)
  calc
    _ = M^5 := by unfold M; ring
    _ ≤ (T*d^q)^5 := pow_le_pow_left₀ hm0.le he 5
    _ = T^5 * (d:ℝ)^(5*q) := by rw [mul_pow,← pow_mul,mul_comm q]
    _ ≤ T^5 * (K * (L * M^2)^2) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by unfold T K; ring

end
end GrowthRoute.Mixed
