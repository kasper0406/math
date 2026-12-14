import GrowthFront

/-! A single high residual label after three simultaneous projections. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext GrowthEigen Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

private theorem separate {a b d a' b' d' c : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a') (hb : 0 ≤ b') (hd : 0 ≤ d')
    (ha' : a' ≤ a) (hb' : b' ≤ b) (hd' : d' ≤ d)
    (ht : c*(a*b*d) < a'*b'*d') : c*a < a' ∧ c*b < b' ∧ c*d < d' := by
  have ha0 := ha.trans ha'
  have hb0 := hb.trans hb'
  have hd0 := hd.trans hd'
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact ht.not_ge (calc
      _ ≤ c*a*b*d := by gcongr
      _ = _ := by ring)
  · by_contra! h
    exact ht.not_ge (calc
      _ ≤ a*(c*b)*d := by gcongr
      _ = _ := by ring)
  · by_contra! h
    exact ht.not_ge (calc
      _ ≤ a*b*(c*d) := by gcongr
      _ = _ := by ring)

theorem spectral_test (X Y Z : M) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : d+c*growth X Y Z < RCLike.re (term X Y Z).trace) :
    ∃ z ∈ nz (lift (X*Y*Z)), c^2*d < z.re := by
  let D := lift (X*Y*Z)
  let p := mass pos D
  let g := growth X Y Z
  have hg : 0 ≤ g := by unfold g growth; positivity
  have hp : d+c*g < p := by
    unfold p D
    rw [split_mass]
    rw [term_trace,← Matrix.mul_assoc] at ht
    exact ht.trans_le (le_add_of_nonneg_right
      (mass_nonneg _ negReal (fun _ => le_max_left _ _)))
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  by_contra! h
  have he : energy pos D ≤ (c^2*d)*p := by
    unfold energy p mass
    rw [← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (max_le (by positivity) (h z hz)) (le_max_left _ _)
  have hw : p^4 ≤ g^2*((c^2*d)*p) := (signed_mass_estimate X Y Z).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hs : (c*g)^2 < p^2 :=
    pow_lt_pow_left₀ (by linarith only [hp,hd]) (by positivity) (by decide)
  have hu : d*p ≤ p^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (mul_nonneg hc hg)).trans hp.le) hp0.le
  have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu hs (by positivity) (by positivity)
  linarith only [hw,hm]

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)

/-- Every near-full product of three orthogonal projectors has a
simultaneously large residual cycle, measured against original growth. -/
theorem step (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : d*r+c*(∑ t, growth (A t) (B t) (C t)) <
      n * (RCLike.re P.trace + RCLike.re Q.trace + RCLike.re R.trace - 2*n^2)) :
    ∃ t, let X := applyP P (A t)
         let Y := applyP Q (B t)
         let Z := applyP R (C t)
         d + c*growth (A t) (B t) (C t) < RCLike.re (term X Y Z).trace ∧
         c*‖A t‖ < ‖X‖ ∧ c*‖B t‖ < ‖Y‖ ∧ c*‖C t‖ < ‖Z‖ ∧
         ∃ z ∈ nz (lift (X*Y*Z)), c^2*d < z.re := by
  obtain ⟨t,ht⟩ : ∃ t, d + c*growth (A t) (B t) (C t) <
      RCLike.re (term (applyP P (A t)) (applyP Q (B t)) (applyP R (C t))).trace := by
    by_contra! h
    have hu := (retain A B C P Q R hid hp hq hr).trans (sum_le_sum fun t _ => h t)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm r] at hu
    exact hs.not_ge hu
  have ha := contract _ hp.1 hp.2 (A t)
  have hb := contract _ hq.1 hq.2 (B t)
  have hh := contract _ hr.1 hr.2 (C t)
  have hl := (le_add_of_nonneg_left hd).trans_lt (ht.trans_le (GrowthCut.tri _ _ _))
  obtain ⟨hx,hy,hz⟩ := separate hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha hb hh hl
  refine ⟨t,ht,hx,hy,hz,spectral_test _ _ _ hc hd (lt_of_le_of_lt ?_ ht)⟩
  unfold growth
  gcongr

#print axioms step
end
end GrowthFront
