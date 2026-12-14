import GrowthCycleEnergy

/-! A signed obstruction to low growth. One must pay either in skew parts
of the individual cyclic products or in negative mixed traces. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]


variable (A B C : τ → Matrix ι ι 𝕜)

/-- Switching a pair of matrices by contracting the coefficient equations. -/
theorem switch (hid : ∑ t, term (A t) (B t) (C t) = 1) (X Y : Matrix ι ι 𝕜) :
    ∑ t, B t * X * A t * Y * C t = Y * X := by
  ext j i
  have he (l m k u : ι) : (∑ t, A t l m * (B t j k * C t u i)) =
      if l=i ∧ j=m ∧ u=k then 1 else 0 := by
    simpa only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] using
      congrArg (fun Z => Z (l,j,u) (i,m,k)) hid
  simp only [Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext u; rw [sum_comm]
  conv_lhs => arg 2; ext u; arg 2; ext m; rw [sum_comm]
  conv_lhs => arg 2; ext u; arg 2; ext m; arg 2; ext l; rw [sum_comm]
  have hw (u m l k : ι) :
      (∑ t, B t j k * X k l * A t l m * Y m u * C t u i) =
      (if l=i ∧ j=m ∧ u=k then 1 else 0) * (Y m u * X k l) := by
    rw [← he,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [hw,ite_mul,one_mul,zero_mul,ite_and]
  simp [eq_comm (a:=j)]

def crossing (s t : τ) :=
  RCLike.re (B t * C s * A t * B s * C t * A s).trace

def cycle (t : τ) := B t * C t * A t

theorem cross_total (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ s, ∑ t, crossing A B C s t = (Fintype.card ι : ℝ)^3 := by
  have h (s : τ) : (∑ t, crossing A B C s t) =
      RCLike.re (term (A s) (B s) (C s)).trace := by
    rw [term_trace,trace_mul_comm]
    unfold crossing
    rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,switch A B C hid]
  simp only [h,← map_sum,← Matrix.trace_sum,hid,trace_one,RCLike.natCast_re]
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  ring

omit [Fintype τ] in
theorem diagonal_crossing (t : τ) :
    ‖cycle A B C t‖^2 = crossing A B C t t +
      ‖cycle A B C t - (cycle A B C t)ᴴ‖^2 / 2 := by
  rw [GrowthFrame.rect_diff,frobenius_norm_conjTranspose,conjTranspose_conjTranspose]
  simp only [cycle,crossing,Matrix.mul_assoc]
  ring

variable [DecidableEq τ]

def cancellation :=
  ∑ s, ∑ t ∈ univ.erase s, max 0 (-crossing A B C s t)

def skewCost := ∑ t, ‖cycle A B C t - (cycle A B C t)ᴴ‖^2 / 2

theorem paid_energy (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, ‖cycle A B C t‖^2 ≤
      (Fintype.card ι : ℝ)^3 + cancellation A B C + skewCost A B C := by
  rw [← cross_total A B C hid,cancellation,skewCost,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [diagonal_crossing,← add_sum_erase _ _ (mem_univ s),add_assoc
    (crossing A B C s s),← sum_add_distrib]
  apply add_le_add_left
  apply le_add_of_nonneg_right
  exact sum_nonneg fun t _ => by linarith only [le_max_right (0:ℝ) (-crossing A B C s t)]

theorem signed_tradeoff (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (Fintype.card ι : ℝ)^12 ≤ (∑ t, weights A B C t)^2 *
      (((Fintype.card ι : ℝ)^3 + cancellation A B C + skewCost A B C) * Fintype.card τ) :=
  (cycle_energy A B C hid).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (paid_energy A B C hid) (Nat.cast_nonneg _)) (sq_nonneg _))

/-- In particular, a nonnegative crossing pattern and Hermitian cycles
force the same penalty as equality in the rank sum. -/
theorem signed_penalty (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hh : ∀ t, (cycle A B C t)ᴴ = cycle A B C t)
    (hc : ∀ s t, s ≠ t → 0 ≤ crossing A B C s t) :
    (Fintype.card ι : ℝ)^9 ≤ (∑ t, weights A B C t)^2 * Fintype.card τ := by
  have hz : cancellation A B C = 0 := by
    refine sum_eq_zero fun s _ => sum_eq_zero fun t ht => ?_
    exact max_eq_left (neg_nonpos.mpr (hc s t (mem_erase.mp ht).1.symm))
  have hs : skewCost A B C = 0 := by simp [skewCost,hh]
  have he := signed_tradeoff A B C hid
  rw [hz,hs,add_zero,add_zero] at he
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide)]
    positivity
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  linarith only [he]

end
end GrowthTurn
