import GrowthSpillAlgorithm

/-! A polynomial growth penalty if one leg has small relative error
in spectral norm after a low-rank approximation. -/
namespace GrowthSpill
open Filter GrowthTurn
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem exponent {J : Type} {l : Filter J} (x m E G : J → ℝ) (hx : Tendsto x l atTop)
    {r a : ℝ} (hr : r < 3)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, m j ≤ x j ^ (r+ε))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, E j ≤ G j * x j ^ (-a+ε))
    (h : ∀ᶠ j in l, 0 < x j → 2*m j ≤ x j^3 → x j^5 ≤ 44*m j*E j)
    (hp : ∀ᶠ j in l, 0 ≤ m j ∧ 0 ≤ G j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, x j ^ (5-r+a-ε) ≤ G j := by
  intro ε he
  let b := min (ε/3) ((3-r)/2)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : 0 < 3-r-b := by unfold b; linarith [min_le_right (ε/3) ((3-r)/2)]
  have h₂ : 0 < ε-2*b := by unfold b; linarith [min_le_left (ε/3) ((3-r)/2)]
  filter_upwards [h,hp,hm b hb,hd b hb,hx.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop h₁).comp hx).eventually (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop h₂).comp hx).eventually (eventually_ge_atTop 44)]
      with j hh hj hu ht hz h₂j h₄j
  change 2 ≤ x j ^ (3-r-b) at h₂j
  change 44 ≤ x j ^ (ε-2*b) at h₄j
  have hs : 2*m j ≤ x j ^ 3 := by
    refine (mul_le_mul h₂j hu hj.1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hz,show 3-r-b+(r+b)=((3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  have hw := hh hz hs
  have hm' := hj.1
  have hg := hj.2
  apply le_of_mul_le_mul_left _ (show 0 < x j ^ (ε-2*b) * x j ^ (r+b) * x j ^ (-a+b) by positivity)
  have h5 : x j ^ (ε-2*b) * x j ^ (r+b) * x j ^ (-a+b) * x j ^ (5-r+a-ε) = x j ^ 5 := by
    rw [← Real.rpow_add hz,← Real.rpow_add hz,← Real.rpow_add hz,
      show ε-2*b+(r+b)+(-a+b)+(5-r+a-ε)=((5:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  rw [h5,mul_assoc _ (x j ^ (-a+b)),mul_comm _ (G j)]
  exact (hw.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul h₄j hu hm' (by positivity)) (by positivity))

variable {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Fintype (T j)]
    (A B O : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (O j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
    (S : ∀ j, T j → Finset (I j)) (d : ∀ j, T j → ℝ)
    (hd : ∀ᶠ j in l, ∀ t, 0 ≤ d j t)
    (he : ∀ᶠ j in l, ∀ t, ∀ i ∉ S j t, sigma (A j t) i ≤ d j t)
local notation "x" => (fun j => (Fintype.card (I j) : ℝ))
local notation "G" => (fun j => price (A j) (B j) (O j))
local notation "E" => (fun j => error (A j) (B j) (O j) (d j))
local notation "R" => (fun j => (Fintype.card (T j) : ℝ))

include h hx hd he in
theorem family (m : J → ℝ) (hs : ∀ᶠ j in l, x j^2 ≤ m j ∧ budget (S j) ≤ m j)
    {r a : ℝ} (hr : r < 3)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, m j ≤ x j ^ (r+ε))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, E j ≤ G j * x j ^ (-a+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, x j ^ (5-r+a-ε) ≤ G j := by
  refine exponent x m E G hx hr hm hu ?_ ?_
  · filter_upwards [h,hd,he,hs] with j hj h₁ h₂ h₃ hn hm'
    exact capped _ _ _ hj _ _ h₁ h₂ hn h₃.1 h₃.2 hm'
  · filter_upwards [hs] with j hj
    exact ⟨(sq_nonneg _).trans hj.1,by unfold price; positivity⟩

include h hx hd he in
theorem one_family (hs : ∀ᶠ j in l, ∀ t, (S j t).card ≤ 1) {a : ℝ}
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ ((9:ℝ)/4+ε))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, E j ≤ G j * x j ^ (-a+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, x j ^ ((11:ℝ)/4+a-ε) ≤ G j := by
  rw [show (11:ℝ)/4 = 5-9/4 by norm_num]
  refine exponent x R E G hx (by norm_num : (9:ℝ)/4 < 3) hm hu ?_ ?_
  · filter_upwards [h,hd,he,hs] with j hj h₁ h₂ h₃ hn hm'
    exact one _ _ _ hj _ _ h₁ h₂ hn h₃ hm'
  · exact Eventually.of_forall fun j => ⟨Nat.cast_nonneg _,by unfold price; positivity⟩

include h hx hd he in
theorem flat_tail (hs : ∀ᶠ j in l, ∀ t, (S j t).card ≤ 1)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ ((9:ℝ)/4+ε))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ t, d j t ≤ x j ^ (-(1:ℝ)/2+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, x j ^ ((13:ℝ)/4-ε) ≤ G j := by
  rw [show (13:ℝ)/4 = 11/4+1/2 by norm_num]
  apply one_family A B O h hx S d hd he hs hm
  intro ε hε
  filter_upwards [hu ε hε] with j hj
  rw [neg_div] at hj
  exact error_le _ _ _ _ hj

#print axioms one_family
#print axioms flat_tail
#print axioms exponent
#print axioms family

end
end GrowthSpill
