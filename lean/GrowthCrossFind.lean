import GrowthCrossArm

/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

theorem projected_dot (R H : U) (hr : Proj R) (hh : Proj H) (hrh : R*H=H)
    (C : M) : let D := applyP H (direction R C)
              (Dᴴ*C).trace = (↑‖applyP R C‖ : 𝕜) * ↑(‖D‖^2) := by
  intro D
  have hd : applyP R D = D := by unfold D; rw [compose,hrh]
  have hd' : applyP H D = D := idem _ hh.2 _
  have he : (‖applyP R C‖ : 𝕜) • direction R C = applyP R C := by
    ext i j
    exact GrowthTurn.restore _ i j
  rw [compression _ hr _ _ hd]
  conv_lhs => rw [← he]
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,compression _ hh _ _ hd']
  change _ * (Dᴴ * D).trace = _
  rw [trace_mul_comm,square_trace]

theorem projected_self (P Q R H : U) (hp : Proj P) (hq : Proj Q)
    (hr : Proj R) (hh : Proj H) (hrh : R*H=H) (A B C : M) :
    let D := applyP H (direction R C)
    hit (direction P A) (direction Q B) D A B C =
      growth (applyP P A) (applyP Q B) (applyP R C) * ‖D‖^2 := by
  intro D
  rw [hit_eq,dot_self P hp,dot_self Q hq,projected_dot _ _ hr hh hrh,
    RCLike.star_def,RCLike.conj_re,← RCLike.ofReal_mul,← RCLike.ofReal_mul,
    ← RCLike.ofReal_mul,RCLike.ofReal_re,growth]
  ring

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

theorem find (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d ν : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hd : 1+9*u*k ≤ d/4)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (H : U) (hh : Proj H) (hrh : R*H=H)
    (t : τ) (ht : d+c*g t < v t) (ha : dev R H (C t) < c*ν) :
    ∃ s, Arm A B C P Q R H u ν t s := by
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
  let D := applyP H Z
  let E := unitFactor (Z-D)
  have hd₀ : 0 < d := by linarith only [hd,mul_nonneg hu hk]
  have hv : c*growth (C t) (A t) (B t) < value C A B R P Q t := by
    have hl := (le_add_of_nonneg_left hd₀.le).trans_lt ht
    rw [value,term_trace,trace_mul_comm]
    rw [value,term_trace,← Matrix.mul_assoc] at hl
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hl
  have hL := large C A B R P Q hr hp hq hv
  have hb : ‖Z-D‖ < ν := angle R H hr hh hrh _ hc hν hL ha
  have hz : applyP R Z = Z := fixed _ hr _
  have hD : applyP R D = D := by unfold D; rw [compose,hrh]
  have hE : applyP R E = E := by unfold E unitFactor; rw [proj_smul,proj_sub,hz,hD]
  have hD' : ‖D‖ ≤ 1 := (contract _ hh.1 hh.2 Z).trans (unit_le _)
  have hm : d < mass A B C P Q R t := by
    exact (le_add_of_nonneg_right (show 0 ≤ c*g t by unfold growth; positivity)).trans_lt
      (ht.trans_le (GrowthCut.tri _ _ _))
  have hZ : ‖Z‖ = 1 := by
    have hne : ‖applyP R (C t)‖ ≠ 0 := by
      intro h
      rw [mass,growth,h,mul_zero] at hm
      exact hm.not_ge hd₀.le
    unfold Z
    rw [direction,unitFactor,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hne]
  have hD₀ : 1/2 < ‖D‖ := by linarith only [norm_sub_norm_le Z D,hZ,hb,hν']
  have ht' : 1+9*u*k < hit X Y D (A t) (B t) (C t) := by
    rw [projected_self P Q R H hp hq hr hh hrh _ _ _]
    have h' : (1:ℝ)/4 ≤ ‖D‖^2 := by nlinarith only [hD₀]
    apply hd.trans_lt
    rw [div_eq_mul_one_div]
    exact (mul_lt_mul_of_pos_right hm (by norm_num : (0:ℝ) < 1/4)).trans_le
      (mul_le_mul_of_nonneg_left h' (hd₀.trans hm).le)
  obtain ⟨s,hne,hw⟩ := witness A B C P Q R hid hk hu hA hB hC X Y Z D E
    (fixed _ hp _) (fixed _ hq _) hz hD hE (unit_le _) (unit_le _) (unit_le _) hD' (unit_le _) t ht'
  exact ⟨s,arm_of_witness A B C P Q R H hu hν t s hne hb hw⟩

#print axioms find
end
end GrowthCross
