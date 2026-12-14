import GrowthCrossEnergy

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

/-- Every cover of the strong edges forces off-diagonal two-leg energy.
The projections and the graph remain fixed throughout. -/
theorem cost (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 < c)
    (hd : 1+3*u*k ≤ d) (hA : Bounded A B C P k) (hB : Bounded B C A Q k)
    (hC : GrowthLow.Cap k (R*factors C A B))
    (hpos : 0 ≤ score A B C P Q R - d*r - c*(∑ t, g t))
    (J : Finset τ) (hJ : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s) :
    (c*(d-1-3*u*k)*(score A B C P Q R - d*r - c*(∑ t, g t)))^2 ≤
      J.card*(k*(8*d^2*(∑ t, g t)+2*k*energy A B C P Q)) := by
  let F (i : J) := C i
  obtain ⟨H,hh,hrh,h₀,h₁⟩ := avoid C A B R F hk hr hC
  have hkill (s : τ) (hs : s ∈ J) : applyP H (C s)=0 := h₀ ⟨s,hs⟩
  have hC' := clip_bound C A B R R hr.1 hr.2 hr.1 hk hC
  let x t := dev R H (C t)
  let y t := 2*d+Real.sqrt (k*row A B C P Q t)
  let a := c*(d-1-3*u*k)
  have hₐ : 0 ≤ a := mul_nonneg hc.le (by linarith only [hd])
  have hg (t) : 0 ≤ g t := by unfold growth; positivity
  have hd₀ := (show 0 ≤ 1+3*u*k by positivity).trans hd
  have he (t) : a*(v t-d-c*g t) ≤ g t*(x t*y t) := by
    by_cases ht : d+c*g t < v t
    · have hp' : a ≤ x t*y t := row_pressure A B C P Q R hid hp hq hr hk hu hc hd hA hB hC'
        J hJ H hh hrh hkill t ht
      have hl : v t-d-c*g t ≤ g t :=
        by linarith only [value_le A B C P Q R hp hq hr t,hd₀,mul_nonneg hc.le (hg t)]
      rw [mul_comm a]
      exact (mul_le_mul_of_nonneg_right hl hₐ).trans (mul_le_mul_of_nonneg_left hp' (hg t))
    exact (mul_nonpos_of_nonneg_of_nonpos hₐ (by linarith only [ht])).trans
      (mul_nonneg (hg t) (mul_nonneg (show 0 ≤ x t from norm_nonneg _)
        (show 0 ≤ y t by unfold y; positivity)))
  have ht := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_comm r,show (∑ t, v t) = score A B C P Q R from rfl] at ht
  have hs : ∑ t, g t * x t^2 ≤ k*J.card := by
    rw [Fintype.card_coe] at h₁
    simpa only [x,growth,mul_comm,mul_left_comm,mul_assoc] using h₁
  have hu' : ∑ t, g t*y t^2 ≤ 8*d^2*(∑ t, g t)+2*k*energy A B C P Q := by
    unfold energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hq' := Real.sq_sqrt (mul_nonneg hk (row_nn A B C P Q t))
    have hh' : y t^2 ≤ 8*d^2+2*k*row A B C P Q t := by
      unfold y
      nlinarith only [hq',sq_nonneg (2*d-Real.sqrt (k*row A B C P Q t))]
    linarith only [mul_le_mul_of_nonneg_left hh' (hg t)]
  refine ((pow_le_pow_left₀ (mul_nonneg hₐ hpos) ht 2).trans (wcs univ g x y hg)).trans ?_
  rw [← mul_assoc (↑J.card : ℝ),mul_comm (↑J.card : ℝ) k]
  exact mul_le_mul hs hu' (sum_nonneg fun t _ => mul_nonneg (hg t) (sq_nonneg _))
    (mul_nonneg hk (by positivity))

#print axioms cost
end
end GrowthCross
