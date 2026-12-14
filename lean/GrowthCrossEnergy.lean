import GrowthCrossLeak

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

/-- Off-diagonal weighted energy in two prescribed directions. -/
def row (t : τ) :=
  ∑ s ∈ univ.erase t, g s *
    (corr (direction P (A t)) (A s) * corr (direction Q (B t)) (B s))^2

def energy := ∑ t, g t * row A B C P Q t

theorem row_nn (t : τ) : 0 ≤ row A B C P Q t := by
  exact sum_nonneg fun _ _ => by unfold growth; positivity

theorem row_leak (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u : ℝ} (hu : 0 ≤ u)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (H : U) (hh : Proj H) (hrh : R*H=H) (t : τ)
    (h : ∀ s, s ≠ t → applyP H (C s) = 0 ∨ ¬edge A B C P Q R u t s) :
    let Z := direction R (C t)
    let D := applyP H Z
    mass A B C P Q R t * ‖D‖^2 ≤
      1+3*u*k+‖Z-D‖*Real.sqrt (k*row A B C P Q t) := by
  intro Z D
  let X := direction P (A t)
  let Y := direction Q (B t)
  let E := unitFactor (Z-D)
  let x s := corr X (A s)*corr Y (B s)
  let y s := corr E (C s)
  have he : applyP R E = E := by
    have hz : applyP R Z = Z := fixed _ hr _
    have hd : applyP R D = D := by unfold D; rw [compose,hrh]
    unfold E unitFactor
    rw [proj_smul,proj_sub,hz,hd]
  have hw : ∑ s, g s * y s^2 ≤ k := by
    simpa only [y,growth,mul_comm,mul_left_comm,mul_assoc] using hC E he (unit_le _)
  have hy : ∑ s ∈ univ.erase t, g s * y s^2 ≤ k :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun s _ _ => by unfold growth; positivity)).trans hw
  refine (leak A B C P Q R hid hp hq hr hu hA hB hC H hh hrh t h).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _))
  rw [mul_comm k]
  exact (wcs _ g x y (fun s => by unfold growth; positivity)).trans
    (mul_le_mul_of_nonneg_left hy (row_nn A B C P Q t))

private theorem row_scalar {c d m ξ η vv a z : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hdm : d ≤ m) (_hξ : 0 ≤ ξ)
    (hη : c*ξ ≤ η) (hv : 1-ξ ≤ vv) (ha : 0 ≤ a)
    (hh : m*vv^2 ≤ d-z+ξ*a) :
    c*z ≤ η*(2*d+a) := by
  have hv' : 1-2*ξ ≤ vv^2 := by nlinarith only [hv,sq_nonneg (vv-1)]
  have he := (mul_le_mul_of_nonneg_left hv' hd).trans
    ((mul_le_mul_of_nonneg_right hdm (sq_nonneg _)).trans hh)
  have hi : z ≤ ξ*(2*d+a) := by linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left hi hc,
    mul_le_mul_of_nonneg_right hη (show 0 ≤ 2*d+a by positivity)]

theorem row_pressure (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 < c)
    (hd : 1+3*u*k ≤ d) (hA : Bounded A B C P k) (hB : Bounded B C A Q k)
    (hC : Bounded C A B R k)
    (J : Finset τ) (hJ : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s)
    (H : U) (hh : Proj H) (hrh : R*H=H) (hkill : ∀ s ∈ J, applyP H (C s)=0)
    (t : τ) (ht : d+c*g t < v t) :
    c*(d-1-3*u*k) ≤ dev R H (C t)*(2*d+Real.sqrt (k*row A B C P Q t)) := by
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hv : c*growth (C t) (A t) (B t) < value C A B R P Q t := by
    have hl := (le_add_of_nonneg_left hd₀.le).trans_lt ht
    rw [value,term_trace,trace_mul_comm]
    rw [value,term_trace,← Matrix.mul_assoc] at hl
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hl
  have hL := large C A B R P Q hr hp hq hv
  by_cases hj : t ∈ J
  · have hh' : c ≤ dev R H (C t) := by
      unfold dev
      rw [show applyP H (unitFactor (C t)) = 0 by
        unfold unitFactor; rw [proj_smul,hkill _ hj,smul_zero],sub_zero]
      exact hL.le
    apply mul_le_mul hh' _ (by linarith only [hd]) (hc.le.trans hh')
    linarith only [hd₀,mul_nonneg hu hk,Real.sqrt_nonneg (k*row A B C P Q t)]
  let Z := direction R (C t)
  let D := applyP H Z
  have hm : d < mass A B C P Q R t :=
    (le_add_of_nonneg_right (show 0 ≤ c*g t by unfold growth; positivity)).trans_lt
      (ht.trans_le (GrowthCut.tri _ _ _))
  have hZ : ‖Z‖ = 1 := by
    have hne : ‖applyP R (C t)‖ ≠ 0 := by
      intro h
      rw [mass,growth,h,mul_zero] at hm
      exact hm.not_ge hd₀.le
    unfold Z
    rw [direction,unitFactor,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hne]
  refine row_scalar hc.le hd₀.le hm.le (norm_nonneg (Z-D)) (dev_bound _ _ hr hh hrh _ hc hL)
    (show 1-‖Z-D‖ ≤ ‖D‖ by linarith only [norm_sub_norm_le Z D,hZ])
    (Real.sqrt_nonneg _) ?_
  rw [show d-(d-1-3*u*k)=1+3*u*k by ring]
  refine row_leak A B C P Q R hid hp hq hr hu hA hB hC H hh hrh t ?_
  intro s _
  by_cases hs : s ∈ J
  · exact Or.inl (hkill _ hs)
  exact Or.inr fun he => hJ t hj s hs ⟨ht,he⟩

#print axioms row_pressure
end
end GrowthCross
