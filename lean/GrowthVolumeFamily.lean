import GrowthVolumeRelative

/-! No coefficient-growth hypothesis is required to get vanishing relative
error when the counting exponent is below five halves. -/
namespace GrowthVolume
open Filter Matrix
noncomputable section

variable {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    (A B O : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (O j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
local notation "x" => (fun j => (Fintype.card (I j) : ℝ))
local notation "R" => (fun j => (Fintype.card (T j) : ℝ))

include h hx in
theorem family {r z : ℝ} (hz : 0 < z) (hr : 4*z + 2*r < 5)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ (r+ε)) :
    Tendsto (fun j => x j ^ z) l atTop ∧
    ∀ᶠ j in l, Cancels (A j) (B j) (O j) (x j ^ z) := by
  refine ⟨(tendsto_rpow_atTop hz).comp hx,?_⟩
  let b := (5-4*z-2*r)/4
  have hb : 0 < b := by unfold b; linarith
  filter_upwards [h,hx.eventually (eventually_gt_atTop 0),hm b hb,
    ((tendsto_rpow_atTop (show 0 < 2*b by positivity)).comp hx).eventually
      (eventually_ge_atTop 64)] with j hj hn hR hc
  change 0 < x j at hn
  change 64 ≤ x j ^ (2*b) at hc
  apply relative _ _ _ hj (by positivity) hn
  have hu := mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (x j ^ z)^4 by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2) (by positivity) (by positivity)
  refine hu.trans_eq ?_
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,
    ← Real.rpow_add hn,show 2*b+z*(4:ℕ)+(r+b)*(2:ℕ) = ((5:ℕ):ℝ) by unfold b; push_cast; ring,
    Real.rpow_natCast]

include h hx in
theorem critical {η : ℝ} (hη : 0 < η) (hη' : η < 1/8)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ ((9:ℝ)/4+ε)) :
    ∀ᶠ j in l, Cancels (A j) (B j) (O j) (x j ^ (1/8-η)) :=
  (family A B O h hx (by linarith : 0 < 1/8-η) (by linarith : 4*(1/8-η)+2*(9/4) < 5) hm).2

#print axioms family
#print axioms critical

end
end GrowthVolume
