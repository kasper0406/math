import GrowthPartnerExact

/-! Asymptotic forced matching with common tests and weight-sensitive thresholds. -/
namespace GrowthPartner
open Filter Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    (A B O : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (O j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
local notation "x" => (fun j => (Fintype.card (I j) : ℝ))
local notation "R" => (fun j => (Fintype.card (T j) : ℝ))

local notation "G" => (fun j => ∑ t, GrowthExact.growth (A j t) (B j t) (O j t))

include h hx in
theorem family {r g η : ℝ} (hr : 2*r < 5) (hη : 0 < η)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ (r+ε))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, G j ≤ x j ^ (g+ε)) :
    ∀ᶠ j in l, Demands (A j) (B j) (O j) (x j ^ (5-r-g-η)) (x j ^ (5-2*r-η)) := by
  let b := min (η/4) ((5-2*r)/4)
  have hb : 0 < b := lt_min (by positivity) (by linarith)
  have ht := min_le_left (η/4) ((5-2*r)/4)
  have hu := min_le_right (η/4) ((5-2*r)/4)
  have hu' : 0 < 5-2*r-2*b := by unfold b; linarith
  have ht' : 0 < η-2*b := by unfold b; linarith
  filter_upwards [h,hx.eventually (eventually_gt_atTop 0),hm b hb,hg b hb,
    ((tendsto_rpow_atTop hu').comp hx).eventually (eventually_ge_atTop (64*1024^4)),
    ((tendsto_rpow_atTop ht').comp hx).eventually (eventually_ge_atTop 524288)]
      with j hj hn hR hG h₁ h₂
  change 0 < x j at hn
  change 64*1024^4 ≤ x j ^ (5-2*r-2*b) at h₁
  change 524288 ≤ x j ^ (η-2*b) at h₂
  apply algorithm _ _ _ hj hn _ (by positivity) (by positivity)
  · have hh : 0 ≤ G j := by
      apply Finset.sum_nonneg
      intro t _
      unfold GrowthExact.growth
      positivity
    have H := mul_le_mul (mul_le_mul_of_nonneg_right
      (show 262144 ≤ x j ^ (η-2*b)/2 by linarith only [h₂]) (Nat.cast_nonneg (Fintype.card (T j))))
      (add_le_add (mul_le_mul_of_nonneg_left hG (show 0 ≤ x j ^ (5-r-g-η) by positivity))
        (mul_le_mul_of_nonneg_left hR (show 0 ≤ x j ^ (5-2*r-η) by positivity)))
      (by positivity) (by positivity)
    apply H.trans
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR
        (show 0 ≤ x j ^ (η-2*b)/2 by positivity))
      (show 0 ≤ x j ^ (5-r-g-η)*x j ^ (g+b) + x j ^ (5-2*r-η)*x j ^ (r+b) by positivity)
    apply hw.trans_eq
    rw [← Real.rpow_add hn,← Real.rpow_add hn,
      show 5-r-g-η+(g+b) = 5-2*r-η+(r+b) by ring,← two_mul,
      show ∀ u v w : ℝ, u/2*v*(2*w) = u*v*w by intros;ring,← Real.rpow_add hn,
      ← Real.rpow_add hn,show η-2*b+(r+b)+(5-2*r-η+(r+b)) = ((5:ℕ):ℝ) by push_cast;ring,
      Real.rpow_natCast]
  · have hh := mul_le_mul h₁ (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2)
      (by positivity) (by positivity)
    apply hh.trans_eq
    rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,
      show 5-2*r-2*b+(r+b)*(2:ℕ) = ((5:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]

include h hx in
theorem critical {η : ℝ} (hη : 0 < η)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ ((9:ℝ)/4+ε))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, G j ≤ x j ^ (3+ε)) :
    ∀ᶠ j in l, Demands (A j) (B j) (O j) (x j ^ (-1/4-η)) (x j ^ (1/2-η)) := by
  simpa only [show (5:ℝ)-9/4-3 = -1/4 by ring,show (5:ℝ)-2*(9/4) = 1/2 by ring] using
    family A B O h hx (by norm_num : (2:ℝ)*(9/4)<5) hη hm hg

#print axioms family
#print axioms critical

end
end GrowthPartner
