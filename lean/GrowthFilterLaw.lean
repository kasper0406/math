import GrowthFilterSlope

/-! The least total mass has a single dual probability distribution.
Positive probability requires positivity at every competitor. -/
namespace GrowthFilter
open Finset Filter Topology Real
noncomputable section

variable {τ : Type} [Fintype τ]
local notation "F" => τ → ℝ

variable (C : Set (τ → ℝ)) (hm : ∀ x ∈ C, ∀ y ∈ C, mix x y ∈ C)
    (q : τ → ℝ) (hq : q ∈ closure C) (hn : ∀ i, 0 ≤ q i)
    (hb : ∀ x ∈ closure C, ∑ i, q i ≤ ∑ i, x i)

include hm hq hn hb in
theorem support (x : F) (hx : x ∈ C) (hx' : ∀ i, 0 ≤ x i) (j : τ) (hj : 0 < q j) :
    0 < x j := by
  classical
  by_contra! hh
  let f (i) := log (x i / q i)
  let a := ((∑ i, q i * f i)+1)/q j
  have hs := slope C hm q hq hn hb x hx (fun i => f i - if i=j then a else 0) (by
    intro i hi
    rcases (hx' i).eq_or_lt with he|he
    · rw [← he]; positivity
    have hne : i ≠ j := by rintro rfl; exact hh.not_gt he
    unfold f
    rw [ite_eq_right hne,sub_zero,exp_log (div_pos he hi)]
    exact (mul_div_cancel₀ _ hi.ne').symm.le)
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at hs
  unfold a at hs
  rw [mul_div_cancel₀ _ hj.ne'] at hs
  linarith

include hm hq hn hb in
theorem entropy (hpos : 0 < ∑ i, q i) (x : F) (hx : x ∈ C) (hx' : ∀ i, 0 ≤ x i) :
    log (∑ i, q i) ≤ GrowthFraction.entropy (fun i => q i / ∑ j, q j)
      + ∑ i, q i / (∑ j, q j) * log (x i) := by
  let m := ∑ i, q i
  have hs := slope C hm q hq hn hb x hx (fun i => log (x i)-log (q i)) (by
    intro i hi
    have hu := support C hm q hq hn hb x hx hx' i hi
    rw [exp_sub,exp_log hu,exp_log hi,mul_div_cancel₀ _ hi.ne'])
  have ht (i : τ) :
      q i / m * log (q i / m) = (q i * log (q i) - q i * log m) / m := by
    rcases (hn i).eq_or_lt with hh|hh
    · simp [← hh]
    rw [log_div hh.ne' hpos.ne',div_mul_eq_mul_div,mul_sub]
  change log m ≤ -(∑ i, q i/m * log (q i/m)) + ∑ i, q i/m * log (x i)
  simp only [ht,div_mul_eq_mul_div,← sum_div,sum_sub_distrib,← sum_mul]
  simp only [mul_sub,sum_sub_distrib] at hs
  rw [← neg_div,← add_div,le_div_iff₀ hpos]
  unfold m
  linarith

theorem variational (hc : C.Nonempty) (hx : ∀ x ∈ C, ∀ i, 0 ≤ x i)
    (hmid : ∀ x ∈ C, ∀ y ∈ C, mix x y ∈ C) {b : ℝ} (hb' : 0 < b)
    (hh : ∀ x ∈ C, b ≤ ∑ i, x i) :
    ∃ p : τ → ℝ, (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ p i) ∧
      ∀ x ∈ C, (∀ i, 0 < p i → 0 < x i) ∧
        log b ≤ GrowthFraction.entropy p + ∑ i, p i * log (x i) := by
  obtain ⟨z,hz,h0,ht⟩ := best C hx hc
  have hu : b ≤ ∑ i, z i := persistent C (f:=fun a => ∑ i, a i) (by fun_prop) hh z hz
  have hd := hb'.trans_le hu
  refine ⟨fun i => z i / ∑ j, z j,by rw [← sum_div,div_self hd.ne'],
    fun i => div_nonneg (h0 i) hd.le,fun x he => ⟨fun i hi => ?_,?_⟩⟩
  · exact support C hmid z hz h0 ht x he (hx x he) i ((div_pos_iff_of_pos_right hd).mp hi)
  · exact (log_le_log hb' hu).trans (entropy C hmid z hz h0 ht hd x he (hx x he))

#print axioms variational

end
end GrowthFilter
