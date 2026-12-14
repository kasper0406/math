import GrowthCrossBudget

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

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

variable [DecidableEq τ]

/-- Row weights discount crowded rows before summation. -/
def harmonic (k c d : ℝ) :=
  ∑ t ∈ univ.filter (fun t => d+c*g t < v t),
    g t / (8*d^2+2*k*row A B C P Q t)

theorem harmonic_cost (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 < c)
    (hd : 1+3*u*k ≤ d) (hA : Bounded A B C P k) (hB : Bounded B C A Q k)
    (hC : GrowthLow.Cap k (R*factors C A B))
    (J : Finset τ) (hJ : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s) :
    (c*(d-1-3*u*k))^2 * harmonic A B C P Q R k c d ≤ J.card*k := by
  let F (i : J) := C i
  obtain ⟨H,hh,hrh,h₀,h₁⟩ := avoid C A B R F hk hr hC
  have hkill (s : τ) (hs : s ∈ J) : applyP H (C s)=0 := h₀ ⟨s,hs⟩
  have hC' := clip_bound C A B R R hr.1 hr.2 hr.1 hk hC
  let x t := dev R H (C t)
  let a := c*(d-1-3*u*k)
  have hₐ : 0 ≤ a := mul_nonneg hc.le (by linarith only [hd])
  have hg (t) : 0 ≤ g t := by unfold growth; positivity
  have hd₀ := (show 0 < 1+3*u*k by positivity).trans_le hd
  have hs : ∑ t, g t * x t^2 ≤ J.card*k := by
    rw [Fintype.card_coe] at h₁
    simpa only [x,growth,mul_comm,mul_left_comm,mul_assoc] using h₁
  unfold harmonic
  rw [mul_sum]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (fun t => d+c*g t < v t) univ)
    (fun s _ _ => mul_nonneg (hg s) (sq_nonneg _))).trans hs)
  refine sum_le_sum fun t ht => ?_
  have hrow := row_nn A B C P Q t
  have hh' : (2*d+Real.sqrt (k*row A B C P Q t))^2 ≤ 8*d^2+2*k*row A B C P Q t := by
    nlinarith only [Real.sq_sqrt (mul_nonneg hk hrow),sq_nonneg (2*d-Real.sqrt (k*row A B C P Q t))]
  have hp' := row_pressure A B C P Q R hid hp hq hr hk hu hc hd hA hB hC'
    J hJ H hh hrh hkill t (mem_filter.mp ht).2
  have h₂ := pow_le_pow_left₀ hₐ hp' 2
  rw [mul_pow (dev _ _ _)] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hh' (sq_nonneg _))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold x
  linarith only [mul_le_mul_of_nonneg_left h₃ (hg t)]

theorem harmonic_matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 < c)
    (hd : 1+3*u*k ≤ d) (hg : (∑ t, g t) ≤ k*(n^2/8)) (m : ℕ) :
    let P := low A B C k
    let Q := low B C A k
    let R := low C A B k
    2*(m:ℝ)*k < (c*(d-1-3*u*k))^2 * harmonic A B C P Q R k c d →
      Pairs (strong A B C P Q R c d u) m := by
  intro P Q R hm
  obtain ⟨hp,_,_,hA⟩ := low_spec A B C hk hg
  obtain ⟨hq,_,_,hB⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨hr,_,hC,_⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  exact matching_of_cover _ hk.le
    (harmonic_cost A B C P Q R hid hp hq hr hk.le hu hc hd hA hB hC) m hm

#print axioms harmonic_cost
#print axioms harmonic_matching
end
end GrowthCross
