import GrowthMubCoherence

/-! The diagonal removed from a translated leg depends only on the shift index.
Distinct indices give orthogonal diagonals. Equal indices cancel the entire
overlap at distinct slopes. -/
namespace GrowthMub
open Finset Matrix GrowthOrbit
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (χ : AddChar K ℂ)
local notation "n" => (Fintype.card K : ℝ)
variable (hχ : χ.IsPrimitive) (h : (2:K) ≠ 0)

variable {J : Type} (X Y : J → K)
local notation "f" => family (chirp χ)
local notation "D" => J × K × K

omit [DecidableEq K] in
theorem translate_entry (t : D) (i k : K) :
    leg (f X t) (f Y t) i k = χ (X t.1*i - Y t.1*k) * proj (chirp χ t.2) i k := by
  simp only [family,leg,proj,vecMulVec_apply,offset,star_mul,← diff]
  ring

omit [DecidableEq K] in
theorem translate_same (t s : D) (ht : t.1 = s.1) :
    ((leg (f X t) (f Y t))ᴴ * leg (f X s) (f Y s)).trace =
      (transition (chirp χ s.2) (chirp χ t.2) : ℂ) := by
  rw [← GrowthOrbit.overlap,Matrix.trace_mul_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
    translate_entry,ht,star_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  have h1 (a : K) : star (χ a) * χ a = 1 := by rw [mul_comm,diff,sub_self]; simp
  have h2 (a : K) (z w : ℂ) : χ a * z * (w * star (χ a)) = z * w := by
    calc
      _ = z * w * (star (χ a) * χ a) := by ring
      _ = _ := by rw [h1,mul_one]
  exact h2 _ _ _

omit [DecidableEq K] in
theorem translate_diag (t : D) (i : K) :
    leg (f X t) (f Y t) i i = χ (i*(X t.1-Y t.1)) * ((1/n:ℝ):ℂ) := by
  rw [translate_entry,proj,leg,vecMulVec_apply,mul_star,size,mul_comm i,sub_mul]

include hχ in
theorem translate_cross (t s : D) :
    (∑ i, star (leg (f X t) (f Y t) i i) * leg (f X s) (f Y s) i i) =
      if X s.1 - Y s.1 = X t.1 - Y t.1 then ((1/n:ℝ):ℂ) else 0 := by
  have he (i : K) :
      star (leg (f X t) (f Y t) i i) * leg (f X s) (f Y s) i i =
        χ (i * ((X s.1 - Y s.1) - (X t.1 - Y t.1))) * ((1/n:ℝ):ℂ)^2 := by
    rw [translate_diag,translate_diag,star_mul,show star ((1/n:ℝ):ℂ) = ((1/n:ℝ):ℂ) by simp,
      mul_sub i (X s.1 - Y s.1) (X t.1 - Y t.1),
      ← diff χ (i * (X s.1 - Y s.1)) (i * (X t.1 - Y t.1))]
    ring
  simp_rw [he,← sum_mul,AddChar.sum_mulShift _ hχ,sub_eq_zero]
  split
  · have hn : (Fintype.card K:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast
    field_simp
  · simp

include hχ h in
theorem off_sharp (hi : Function.Injective (fun j => X j - Y j)) (t s : D) (hne : t ≠ s) :
    ‖((off (leg (f X t) (f Y t)))ᴴ * off (leg (f X s) (f Y s))).trace‖ ≤ 1/n := by
  rw [off_trace_sub,translate_cross χ hχ]
  by_cases ht : t.1 = s.1
  · rw [translate_same χ X Y t s ht,ht,ite_eq_left rfl]
    by_cases ha : s.2.1 = t.2.1
    · have he : s.2.2 ≠ t.2.2 := fun hb => hne (Prod.ext ht (Prod.ext ha.symm hb.symm))
      have hz : transition (chirp χ s.2) (chirp χ t.2) = 0 := by
        change transition (chirp χ (s.2.1,s.2.2)) (chirp χ (t.2.1,t.2.2)) = 0
        rw [ha,ortho χ hχ _ _ _ he]
      rw [hz,Complex.ofReal_zero,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [distinct χ hχ h _ _ ha,sub_self,norm_zero]
    positivity
  rw [ite_eq_right (fun h => ht (hi h).symm),sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [leg_overlap]
  classical
  have hq := GrowthOrbit.cross X Y (frame χ hχ h) hi t s
  rw [ite_eq_right hne,zero_add] at hq
  refine hq.trans ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

#print axioms off_sharp
end
end GrowthMub
