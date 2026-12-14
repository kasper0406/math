import GrowthPowerTest
import GrowthCrossBarrier

/-! The ordinary traces of the ten-product formula pass the first test
at b = 4. Its two distinguished terms already fail at the second power. -/
namespace GrowthCross.Example
open GrowthTurn GrowthEigen Matrix

variable {δ : ℝ}

theorem second_large (h : Small δ) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    1 ≤ δ^2 * ((cycle (A δ) (B δ) (C δ) (.inl i))^2).trace := by
  have he : ((cycle (A δ) (B δ) (C δ) (.inl i))^2).trace =
      (w δ i)^2 * ((q (node δ i))^2+1) := by
    rw [sq]
    simp only [cycle,A,B,C,Sum.elim_inl,Matrix.mul_smul,Matrix.smul_mul,D_mul,
      trace_smul,smul_eq_mul,D_trace,q]
    ring
  have hw : 1 ≤ (δ*w δ i)^2 := by
    rcases hi with rfl|rfl
    · nlinarith only [(w_zero_bound h).1]
    · nlinarith only [(w_one_bound h).1]
  rw [he,← mul_assoc,← mul_pow]
  exact one_le_mul_of_one_le_of_one_le hw (le_add_of_nonneg_left (sq_nonneg _))

theorem second_detects (h : Small δ) :
    (∀ i, 0 < (cycle (A δ) (B δ) (C δ) i).trace ∧
      (cycle (A δ) (B δ) (C δ) i).trace ≤ 2*4) ∧
    ∀ i : Fin 4, i = 0 ∨ i = 1 →
      2*4^2 < ((cycle (A δ) (B δ) (C δ) (.inl i))^2).trace ∧
      ¬PowerTest (cycle (A δ) (B δ) (C δ) (.inl i)) 4 := by
  refine ⟨fun i => ⟨positive h i,by linarith only [trace_bound h i]⟩,fun i hi => ?_⟩
  suffices hh : 2*4^2 < ((cycle (A δ) (B δ) (C δ) (.inl i))^2).trace by
    refine ⟨hh,fun hp => not_le.mpr hh ?_⟩
    simpa only [Fintype.card_fin,Nat.cast_ofNat,RCLike.re_to_real] using hp 1 (by decide)
  by_contra! h'
  have hu := (second_large h i hi).trans (mul_le_mul_of_nonneg_left h' (sq_nonneg δ))
  nlinarith only [hu,pow_le_pow_left₀ h.pos.le h.cap 2]

end GrowthCross.Example
