import GrowthSpillIndependent

/-! Spectral requirements on any family with simultaneous upper exponents
on product count and Euclidean growth. -/
namespace GrowthSpill
open Filter GrowthTurn Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Fintype (T j)]
    (A B O : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (O j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
local notation "x" => (fun j => (Fintype.card (I j) : ℝ))
local notation "G" => (fun j => price (A j) (B j) (O j))
local notation "R" => (fun j => (Fintype.card (T j) : ℝ))

include h hx in
theorem independent_family {r g u s : ℝ} (hu : 0 ≤ u) (hr : r+u < 3)
    (hs : r+u+g-s < 5)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ (r+ε))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, G j ≤ x j ^ (g+ε)) :
    ∀ᶠ j in l, ∃ S : Finset (T j), S.card = ⌊x j^2/8⌋₊ ∧
      (∀ t ∈ S, x j ^ u < ((large (O j t)ᵀ (x j ^ (-s))).card:ℝ)) ∧
      LinearIndependent (K j) (fun t:S => A j t.val) ∧
      LinearIndependent (K j) (fun t:S => B j t.val) := by
  let b := min ((3-r-u)/2) ((5-r-u-g+s)/3)
  have hb : 0 < b := by unfold b; apply lt_min <;> linarith
  have h₁ : 0 < 3-r-u-b := by linarith only [hr,show b ≤ (3-r-u)/2 from min_le_left _ _]
  have h₂ : 0 < 5-r-u-g+s-2*b := by linarith only [hs,show b ≤ (5-r-u-g+s)/3 from min_le_right _ _]
  filter_upwards [h,hm b hb,hg b hb,hx.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop h₁).comp hx).eventually (eventually_ge_atTop 4),
    ((tendsto_rpow_atTop h₂).comp hx).eventually (eventually_gt_atTop 36)]
      with j hj hR hG h1 h₄ h₃₆
  change 1 ≤ x j at h1
  change 4 ≤ x j ^ (3-r-u-b) at h₄
  change 36 < x j ^ (5-r-u-g+s-2*b) at h₃₆
  have hz : 0 < x j := zero_lt_one.trans_le h1
  let a := ⌊x j ^ u⌋₊
  have ha : 1 ≤ (a:ℝ) := by
    have hh : 1 ≤ a := Nat.le_floor (by simpa using Real.one_le_rpow h1 hu)
    exact_mod_cast hh
  have hd : 0 ≤ x j ^ (-s) := by positivity
  have hn := GrowthFold.count (A j) (B j) (fun t => (O j t)ᵀ) (fun _ => 1)
    (fun _ => zero_le_one) (by simpa using GrowthAlgorithm.coefficients _ _ _ hj) hz
  have hm' : x j ^ 2 ≤ R j * a := hn.trans (le_mul_of_one_le_right (by positivity) ha)
  have h₀ : R j * a ≤ x j ^ (r+b+u) := by
    rw [Real.rpow_add hz]
    exact mul_le_mul hR (Nat.floor_le (by positivity)) (by positivity) (by positivity)
  have hr' : 4*(R j*a) ≤ x j ^ 3 := by
    refine (mul_le_mul h₄ h₀ (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hz,show 3-r-u-b+(r+b+u)=((3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  have hj' : 8*(⌊x j ^ 2 / 8⌋₊:ℝ) ≤ x j ^ 2 := by
    linarith only [Nat.floor_le (show 0 ≤ x j ^ 2 / 8 by positivity)]
  have hg' : 36*(R j*a)*(G j * x j ^ (-s)) < x j^5 := by
    calc
      _ ≤ 36*x j^(r+b+u)*(x j^(g+b)*x j^(-s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num))
          (mul_le_mul_of_nonneg_right hG hd) (by unfold price; positivity) (by positivity)
      _ < x j^(5-r-u-g+s-2*b)*x j^(r+b+u)*(x j^(g+b)*x j^(-s)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₃₆ (by positivity)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hz,← Real.rpow_add hz,← Real.rpow_add hz,
          show 5-r-u-g+s-2*b+(r+b+u)+(g+b+ -s)=((5:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  obtain ⟨S,hS,hσ,hA,hB⟩ := independent_outputs _ _ _ hj a _ _ hz hd hm' hr' hj' hg'
  exact ⟨S,hS,fun t ht => Nat.floor_lt (by positivity) |>.mp (hσ t ht),hA,hB⟩

#print axioms independent_family

include h hx in
theorem critical {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ ((9:ℝ)/4+ε))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, G j ≤ x j ^ ((3:ℝ)+ε)) :
    ∀ᶠ j in l, ∃ S : Finset (T j), S.card = ⌊x j^2/8⌋₊ ∧
      (∀ t ∈ S, x j ^ (1/4-η) < ((large (O j t)ᵀ (x j ^ (-(1/2-η/2)))).card:ℝ)) ∧
      LinearIndependent (K j) (fun t:S => A j t.val) ∧
      LinearIndependent (K j) (fun t:S => B j t.val) :=
  independent_family A B O h hx (by linarith : 0 ≤ 1/4-η)
    (by linarith : 9/4+(1/4-η) < 3) (by linarith : 9/4+(1/4-η)+3-(1/2-η/2) < 5) hm hg

#print axioms critical

end
end GrowthSpill
