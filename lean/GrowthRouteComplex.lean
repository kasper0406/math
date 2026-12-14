import GrowthRouteChecksum

/-! A complex-weighted batch obstruction. No noncancellation assumption,
no bound on individual coefficients and no rank restriction within a batch. -/
namespace GrowthRoute.Digits
open Finset Matrix GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

def rot (s : ℂ) : ℂ := star s / ‖s‖

theorem rot_le (s : ℂ) : ‖rot s‖ ≤ 1 := by
  by_cases h : s = 0
  · simp [h,rot]
  simp [rot,h]

theorem rot_apply (s : ℂ) : rot s * s = ‖s‖ := by
  by_cases h : s = 0
  · simp [h]
  rw [rot,div_mul_eq_mul_div,mul_comm (star s),Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  field_simp [h]

variable {q d b : ℕ} {τ ρ β : Type} [Fintype τ] [Fintype ρ] [Fintype β]
  [NeZero d]

def mixing (d : ℕ) [NeZero d] (r : τ → Copy q b) (g : τ → ℂ) :
    Matrix (Free q d) (Free q d) ℂ :=
  (Matrix.of fun (x : Free q d) t =>
    rot (∑ s, g s) * g t * codePhase (r t) (encode x)) *
  (Matrix.of fun t (y : Free q d) => star (codePhase (r t) (encode y)))

theorem mixing_rank (r : τ → Copy q b) (g : τ → ℂ) :
    (mixing d r g).rank ≤ Fintype.card τ :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem mixing_entry (r : τ → Copy q b) (g : τ → ℂ) (x y : Free q d) :
    mixing d r g x y = rot (∑ s, g s) *
      ∑ t, g t * (codePhase (r t) (encode x) * star (codePhase (r t) (encode y))) := by
  simp only [mixing,Matrix.mul_apply,Matrix.of_apply,mul_sum,mul_assoc]

theorem mixing_diag (r : τ → Copy q b) (g : τ → ℂ) (x : Free q d) :
    mixing d r g x x = ‖∑ s, g s‖ := by
  rw [mixing_entry]
  have he (t : τ) : codePhase (r t) (encode x) * star (codePhase (r t) (encode x)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit]
    norm_num
  simp only [he,mul_one,rot_apply]

variable [NeZero b]

theorem sees_mixing (hb : 100*((q:ℤ)+1)*(radix q d) ≤ b)
    (r : τ → Copy q b) (g : τ → ℂ) (v : ρ → Output q b)
    (he : ∀ h p, entry v h p = ∑ t, g t * coeff (r t) h p) :
    Sees (signedProbe hb) (mixing d r g) v 1 := by
  intro c a x y hy u
  rw [he,mixing_entry,one_pow,one_mul]
  have hy' : encode y ∈ tag c (encode x) := (mem_filter.mp hy).2
  simp only [signedProbe,coeff_probe hb _ _ _ _ _ hy',norm_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (rot_le _)

/-- Low-rank kernels obstruct arbitrary batched recomposition, including
signed weights and complex interpolation. Repeated copies may cancel.
The weight condition is automatic if one diagonal target coefficient is 1. -/
theorem signed_fourier (hb : 100*((q:ℤ)+1)*(radix q d) ≤ b)
    (hk : 2*(Fintype.card τ : ℝ) ≤ (d:ℝ)^q)
    (r : β → τ → Copy q b) (g : β → τ → ℂ)
    (hm : ∑ i, ∑ t, g i t = 1) (v : β → ρ → Output q b)
    (hv : ∀ i h p, entry (v i) h p = ∑ t, g i t * coeff (r i t) h p) :
    (radix q d : ℝ)^(4*q) * (d:ℝ)^q ≤
      2*((q:ℝ)+1)*Fintype.card τ*(∑ i, growth (v i))^2 := by
  have hc : (Fintype.card (Free q d) : ℝ) = (d:ℝ)^q := by simp [Free]
  have h (i : β) := rank_batch (signedProbe hb) mask_directed (Fintype.card τ) (by positivity)
    (hk.trans hc.ge) _ (norm_nonneg _) _ (Nat.cast_le.mpr (mixing_rank (d:=d) (r i) (g i)))
    (mixing_diag (r i) (g i)) (v i) (sees_mixing hb (r i) (g i) (v i) (hv i))
  have hs : (1:ℝ) ≤ ∑ i, ‖∑ t, g i t‖ := by
    simpa [hm] using norm_sum_le univ (fun i => ∑ t, g i t)
  have he := sum_squared (a := (Fintype.card (Choice q d) : ℝ)^2 *
      Fintype.card (Choice q d × Choice q d) * Fintype.card (Free q d))
    (b := 2 * (Fintype.card (Coord q) : ℝ) * Fintype.card τ) (by positivity) (by positivity)
    (fun i => ‖∑ t, g i t‖) (fun i => growth (v i)) (fun _ => growth_nn _) h
  have hb' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hs 2)
    (show 0 ≤ (Fintype.card (Choice q d) : ℝ)^2 *
      Fintype.card (Choice q d × Choice q d) * Fintype.card (Free q d) by positivity)).trans he
  simp only [Choice,Free,Coord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,one_pow,mul_one] at hb'
  unfold radix
  push_cast
  convert hb' using 1
  ring

#print axioms signed_fourier
end
end GrowthRoute.Digits
