import GrowthBatchTransfer

/-! Any square price law passes to equal rectangular sums with the
volume replacing the cube of the side. The normalized price uses one
factor for the number of copies in each of count and growth. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 α ρ I J K : Type} [RCLike 𝕜] [Fintype α] [Fintype ρ]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq α] [DecidableEq I]
  [DecidableEq J] [DecidableEq K]

abbrev volume (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :=
  Fintype.card I * Fintype.card J * Fintype.card K

theorem Independent.positive {w : ρ → Many 𝕜 α I J K} (hw : Independent w)
    (hm : 1 < Fintype.card α) (hn : 1 < volume I J K) : 0 < growth w := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨p,q,z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (I × J × K) by
    rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc]
    exact lt_trans zero_lt_one hn)
  have he : ∑ t, (w t).x () (i,p,q) * ((w t).y () (i,q,z) * (w t).z () (i,z,p)) = 1 := by
    rw [← value_apply,hw]
    simp [matrix]
  have ht (t) : 0 ≤ mass (w t) := by unfold mass; positivity
  by_contra! h
  have hh (t) : mass (w t) = 0 :=
    le_antisymm ((single_le_sum (f:=fun a => mass (w a)) (fun a _ => ht a) (mem_univ t)).trans h)
      (ht t)
  have hz (t) : (w t).x () (i,p,q) * ((w t).y () (i,q,z) * (w t).z () (i,z,p)) = 0 := by
    have hu := hh t
    simp only [mass,mul_eq_zero,norm_eq_zero] at hu
    rcases hu with hu|hu|hu <;> simp [hu]
  simp [hz] at he

private theorem third {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (x^(t/3))^3 = x^t := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem cube_exp {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (x^3)^t = (x^t)^3 := by
  rw [← Real.rpow_natCast_mul hx,← Real.rpow_mul_natCast hx,mul_comm]

/-- Every universal eventual square monomial bound transfers with no
leading constant. Exponents are arbitrary reals with a ≥ 0. -/
theorem Independent.monomial {w : ρ → Many 𝕜 α I J K} (hw : Independent w)
    (hm : 1 < Fintype.card α) (hr : Fintype.card α < Fintype.card ρ)
    (hn : 1 < volume I J K) (N : ℕ) (a b c C : ℝ) (ha : 0 ≤ a)
    (bound : ∀ (u s : ℕ) (G : ℝ), N ≤ u → 0 < G → Feasible 𝕜 u s G →
      (u:ℝ)^c ≤ C * ((s:ℝ)^a * G^b)) :
    (volume I J K:ℝ)^(c/3) ≤
      ((Fintype.card ρ : ℝ) / Fintype.card α)^a * (growth w / Fintype.card α)^b := by
  have hg := hw.positive hm hn
  have hu := (rectangular w hw hm hr).monomial hn
    (pow_pos (lt_trans zero_lt_one hm) _) (pow_pos (lt_trans (lt_trans zero_lt_one hm) hr) _)
    (pow_pos hg _) N a b c C ha bound
  rw [Nat.cast_pow,Nat.cast_pow,← div_pow,← div_pow,
    cube_exp (by positivity),cube_exp (by positivity),← mul_pow] at hu
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [third (by positivity)]
  exact hu

/-- A square growth threshold at exponent a transfers below the strict
rectangular normalized count threshold volume^(a/3). -/
theorem Independent.threshold {w : ρ → Many 𝕜 α I J K} (hw : Independent w)
    (hm : 1 < Fintype.card α) (hr : Fintype.card α < Fintype.card ρ)
    (hn : 1 < volume I J K) (N : ℕ) (a b : ℝ)
    (bound : ∀ (u s : ℕ) (G : ℝ), N ≤ u → 0 < G → Feasible 𝕜 u s G →
      (s:ℝ) ≤ (u:ℝ)^a → (u:ℝ)^b ≤ G)
    (hp : (Fintype.card ρ:ℝ)/Fintype.card α < (volume I J K:ℝ)^(a/3)) :
    (volume I J K:ℝ)^(b/3) ≤ growth w / Fintype.card α := by
  have hg := hw.positive hm hn
  have hu := (rectangular w hw hm hr).threshold hn
    (pow_pos (lt_trans zero_lt_one hm) _) (pow_pos (lt_trans (lt_trans zero_lt_one hm) hr) _)
    (pow_pos hg _) N a b bound
  have hs := pow_lt_pow_left₀ hp (by positivity) (show (3:ℕ) ≠ 0 by decide)
  rw [third (by positivity)] at hs
  rw [Nat.cast_pow,Nat.cast_pow,← div_pow,← div_pow] at hu
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [third (by positivity)]
  exact hu hs
#print axioms Independent.monomial
#print axioms Independent.threshold
end
end GrowthBatch
