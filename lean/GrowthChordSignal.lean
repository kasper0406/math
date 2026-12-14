import GrowthChordGap

/-! Projector overlap tests determined by the two input lists alone. -/
namespace GrowthChord
open Matrix GrowthFrame GrowthAlignment GrowthLow Finset GrowthSpreadNext GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "γ" => (∑ t, g t)

variable [DecidableEq τ]

/-- Observable from the two lists alone. For a positive Gram eigenvalue
this is n times the corresponding normalized left singular vector's
squared projection on the multiplication flattening range. -/
def signal (t : τ) :=
  let Y := frame B C (fun _ => 1)
  (∑ i, ‖((Y*basis Y)ᴴ * target ι 𝕜) t i‖^2) / raw B C t

theorem signal_eq (hid : ∑ t, term (A t) (B t) (C t) = 1) (t : τ) :
    let Y := frame B C (fun _ => 1)
    signal B C t = raw B C t * mass Y (rows A g) t := by
  intro Y
  have he : Y * rows A g = target ι 𝕜 := exact_frame A B C (fun _ => 1) g hid (fun _ => one_mul _)
  change (∑ i, ‖((Y*basis Y)ᴴ * target ι 𝕜) t i‖^2) / eig Y t = eig Y t * _
  rw [← he,transformed]
  simp only [diagonal_mul,norm_mul,mul_pow,RCLike.norm_ofReal,sq_abs,← mul_sum,mass]
  by_cases hz : eig Y t = 0
  · simp [hz]
  field_simp

theorem signal_bounds (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    (∀ i, 0 ≤ signal B C i ∧ signal B C i ≤ n) ∧
    ∑ i, signal B C i = n^3 ∧ ∑ i, raw B C i * signal B C i ≤ r ∧
    ∑ i, signal B C i / Real.sqrt (raw B C i) ≤ Real.sqrt n * γ := by
  let Y := frame B C (fun _ => 1)
  let x := mass Y (rows A g)
  have he (i) : signal B C i = raw B C i*x i := signal_eq _ _ _ hid _
  have hm := moments A B C hid (fun _ => 1) g (fun _ => one_mul _)
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · rw [he]
    exact ⟨mul_nonneg (hm.nonneg i) (hm.mass_nn i),hm.cap _⟩
  · simp_rw [he]
    exact hm.first
  · simp_rw [he,← mul_assoc,← sq]
    simpa only [x,Y,raw,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using hm.second
  refine le_trans (sum_le_sum (s:=univ) (fun i _ => ?_)) (polar A B C hid)
  change signal B C i / Real.sqrt (raw B C i) ≤ Real.sqrt (raw B C i)*x i
  rw [he]
  have hv : 0 ≤ raw B C i := hm.nonneg i
  rcases hv.eq_or_lt with hz | hp
  · simp [← hz]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp),mul_right_comm _ (x i),Real.mul_self_sqrt hp.le]

/-- The window must carry signal, even if extraneous modes have been
introduced by adding cancelling columns. -/
theorem signal_gap (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    n^3 ≤ Real.sqrt (a*n) * γ + r/b + ∑ i ∈ band (raw B C) a b, signal B C i := by
  obtain ⟨hn,hs,hh,hl⟩ := signal_bounds _ _ _ hid
  let V := band (raw B C) a b
  have he (i) : signal B C i ≤ Real.sqrt a * (signal B C i / Real.sqrt (raw B C i)) +
      raw B C i * signal B C i / b + (if i ∈ V then signal B C i else 0) := by
    have hg : 0 ≤ raw B C i := eig_nn _ _
    have hp := (hn i).1
    have h₁ := mul_nonneg (Real.sqrt_nonneg a) (div_nonneg hp (Real.sqrt_nonneg (raw B C i)))
    have h₂ := div_nonneg (mul_nonneg hg hp) hb.le
    by_cases hj : i ∈ V
    · rw [ite_eq_left hj]
      linarith only [h₁,h₂]
    rw [ite_eq_right hj,add_zero]
    by_cases hz : raw B C i ≤ a
    · refine le_trans ?_ (le_add_of_nonneg_right h₂)
      rcases hg.eq_or_lt with hzero | hpos
      · have hv : signal B C i = 0 := by rw [signal_eq _ _ _ hid,← hzero,zero_mul]
        simp [hv]
      rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hpos),mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hz) hp
    have hb' : b ≤ raw B C i := le_of_not_ge
      (fun hv => hj (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hz,hv⟩))
    refine le_trans ?_ (le_add_of_nonneg_left h₁)
    rw [le_div_iff₀ hb,mul_comm]
    exact mul_le_mul_of_nonneg_right hb' hp
  have hw := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [hs,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at hw
  rw [Real.sqrt_mul' a (show 0 ≤ n by positivity),mul_assoc]
  exact hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right hh hb.le)) le_rfl)

#print axioms signal_bounds
#print axioms signal_gap
end
end GrowthChord
