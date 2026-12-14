import GrowthCrossFork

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

omit [Fintype τ] in
theorem wcs (J : Finset τ) (w x y : τ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∑ s ∈ J, w s * (x s * y s))^2 ≤
      (∑ s ∈ J, w s * x s^2)*(∑ s ∈ J, w s * y s^2) := by
  have hh := sum_mul_sq_le_sq_mul_sq J (fun s => Real.sqrt (w s)*x s)
    (fun s => Real.sqrt (w s)*y s)
  have he (s) : Real.sqrt (w s)*x s * (Real.sqrt (w s)*y s) = w s * (x s * y s) := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hw _)]
  simpa only [he,mul_pow,Real.sq_sqrt (hw _)] using hh

theorem dev_bound (R H : U) (hr : Proj R) (hh : Proj H) (hrh : R*H=H)
    (C : M) {c : ℝ} (hc : 0 < c) (hl : c < ‖applyP R (unitFactor C)‖) :
    c*‖direction R C - applyP H (direction R C)‖ ≤ dev R H C := by
  by_contra! h
  have hn : 0 ≤ dev R H C := norm_nonneg _
  have hp := pos_of_mul_pos_right (hn.trans_lt h) hc.le
  exact (lt_irrefl _ (angle R H hr hh hrh C hc.le hp hl h))

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

variable [DecidableEq τ]

theorem leak (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u : ℝ} (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (H : U) (hh : Proj H) (hrh : R*H=H) (t : τ)
    (h : ∀ s, s ≠ t → applyP H (C s) = 0 ∨ ¬edge A B C P Q R u t s) :
    let X := direction P (A t)
    let Y := direction Q (B t)
    let Z := direction R (C t)
    let D := applyP H Z
    let E := unitFactor (Z-D)
    mass A B C P Q R t * ‖D‖^2 ≤
      1+3*u*k+‖Z-D‖*(∑ s ∈ univ.erase t, g s *
        ((corr X (A s)*corr Y (B s))*corr E (C s))) := by
  intro X Y Z D E
  let f s := hit X Y D (A s) (B s) (C s)
  let w s := response A B C X Y Z u s
  let y s := g s * ((corr X (A s)*corr Y (B s))*corr E (C s))
  have hs : ∑ s, f s ≤ 1 := by
    have hx : ‖X‖ ≤ 1 := unit_le _
    have hy : ‖Y‖ ≤ 1 := unit_le _
    have hz : ‖D‖ ≤ 1 := (contract _ hh.1 hh.2 Z).trans (unit_le _)
    unfold f hit
    rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,← conjTranspose_sum,col_trace A B C hid]
    refine (GrowthCut.tri _ _ _).trans ?_
    calc
      _ ≤ 1 * 1 * (1:ℝ) := by gcongr
      _ = 1 := by norm_num
  have hw : ∑ s ∈ univ.erase t, w s ≤ 3*u*k :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun s _ _ => response_nn _ _ _ _ _ _ hu s)).trans
      (response_le A B C P Q R hu hA hB hC X Y Z (fixed _ hp _) (fixed _ hq _) (fixed _ hr _)
        (unit_le _) (unit_le _) (unit_le _))
  have he (s) (hne : s ≠ t) : -f s ≤ w s + ‖Z-D‖ * y s := by
    have hy : 0 ≤ y s := by unfold y growth corr; positivity
    have hw' : 0 ≤ w s := response_nn _ _ _ _ _ _ hu _
    rcases h s hne with h₁ | h₂
    · have hD : applyP H D = D := idem _ hh.2 _
      unfold f
      rw [hit_eq,compression _ hh _ _ hD,h₁,Matrix.mul_zero,trace_zero,mul_zero,
        mul_zero,star_zero,map_zero,neg_zero]
      exact add_nonneg hw' (by positivity)
    have hl : -hit X Y Z (A s) (B s) (C s) ≤ w s := by
      by_contra! h'
      obtain ⟨ha,hb,hc⟩ := gain hu (h'.trans_le (neg_le_abs _))
      exact h₂ ⟨hne,neg_pos.mp (hw'.trans_lt h'),ha,hb,hc,h'⟩
    have h' : hit X Y E (A s) (B s) (C s) ≤ y s :=
      (le_abs_self _).trans (hit_abs _ _ _ _ _ _)
    unfold f
    rw [hit_split X Y Z D,neg_sub,sub_eq_neg_add]
    exact add_le_add hl (mul_le_mul_of_nonneg_left h' (norm_nonneg _))
  have hi := sum_le_sum (s:=univ.erase t) (fun s hs => he s (mem_erase.mp hs).1)
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum] at hi
  rw [← add_sum_erase _ _ (mem_univ t)] at hs
  have ht : f t = mass A B C P Q R t * ‖D‖^2 := projected_self _ _ _ _ hp hq hr hh hrh _ _ _
  rw [ht] at hs
  change _ ≤ 1+3*u*k+‖Z-D‖*(∑ s ∈ univ.erase t, y s)
  linarith only [hs,hi,hw]

#print axioms leak
end
end GrowthCross
