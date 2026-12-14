import GrowthTurnSpectral

/-! Any exact algorithm must pay a collective cost in the small
singular values of each coefficient matrix, even if the total growth
is allowed to exceed the classical cost. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜

def gain (A B C : M) (i : ι) :=
  ‖A‖ * RCLike.re (outer (a A i) (c A i) * (B*C)).trace

def charge (δ : ℝ) (A B C : M) (i : ι) : ℝ :=
  if sigma A i ≤ δ then min 2 (growth A B C * sigma A i) else 0

def half (A : M) := (∑ i, Real.sqrt (sigma A i))^2

theorem charge_nonneg (δ : ℝ) (A B C : M) (i : ι) :
    0 ≤ charge δ A B C i := by
  unfold charge growth
  split
  · exact le_min (by norm_num) (mul_nonneg (by positivity) (sigma_nonneg A i))
  · exact le_rfl

theorem charge_le (δ : ℝ) (A B C : M) (i : ι) :
    charge δ A B C i ≤ min 2 (growth A B C * sigma A i) := by
  unfold charge growth
  split
  · exact le_rfl
  · exact le_min (by norm_num) (mul_nonneg (by positivity) (sigma_nonneg A i))

theorem per_term (δ : ℝ) (hd : 0 < δ) (A B C : M) :
    2 * ∑ i, min 1 ((growth A B C * sigma A i + gain A B C i)/2) ≤
      2/δ^2 + δ * growth A B C + ∑ i, charge δ A B C i := by
  let S := univ.filter fun i => sigma A i ≤ δ ∧ growth A B C * sigma A i < 2
  have hh : ∑ i ∈ S, gain A B C i ≤ δ * growth A B C :=
    tail_trace _ _ _ _ _ hd.le fun _ hi => (mem_filter.mp hi).2.1
  unfold S at hh
  rw [sum_filter] at hh
  have hp (i : ι) :
      2 * min 1 ((growth A B C * sigma A i + gain A B C i)/2) ≤
        2 / δ^2 * (sigma A i)^2 +
        (if sigma A i ≤ δ ∧ growth A B C * sigma A i < 2 then gain A B C i else 0) +
        charge δ A B C i := by
    have hu : 0 ≤ 2 / δ^2 * (sigma A i)^2 := by positivity
    unfold charge
    by_cases h : sigma A i ≤ δ
    · by_cases hg : growth A B C * sigma A i < 2
      · rw [ite_eq_left ⟨h,hg⟩,ite_eq_left h,min_eq_right hg.le]
        linarith only [hu,min_le_right (1:ℝ) ((growth A B C * sigma A i + gain A B C i)/2)]
      · rw [ite_eq_right (fun h => hg h.2),ite_eq_left h,min_eq_left (le_of_not_gt hg)]
        linarith only [hu,min_le_left (1:ℝ) ((growth A B C * sigma A i + gain A B C i)/2)]
    · rw [ite_eq_right (fun hh => h hh.1),ite_eq_right h,add_zero,add_zero]
      have ht : 2 ≤ 2/δ^2 * (sigma A i)^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (le_of_not_ge h) 2)
          (by norm_num)
      linarith only [ht,min_le_left (1:ℝ) ((growth A B C * sigma A i + gain A B C i)/2)]
  have he := sum_le_sum (s:=univ) (fun i _ => hp i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.mul_sum] at he
  refine he.trans (add_le_add (add_le_add ?_ hh) le_rfl)
  exact mul_le_of_le_one_right (by positivity) (sigma_sum A)

theorem charge_sqrt (δ : ℝ) (A B C : M) :
    ∑ i, charge δ A B C i ≤
      Real.sqrt (2*growth A B C) * ∑ i, Real.sqrt (sigma A i) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => (charge_le δ A B C i).trans ?_
  have hg : 0 ≤ 2*growth A B C := by unfold growth; positivity
  rw [← Real.sqrt_mul hg,mul_assoc]
  generalize growth A B C * sigma A i = x
  rcases le_total x 2 with hx|hx
  · rw [min_eq_right hx]
    rcases le_total x 0 with hz|hz
    · exact hz.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [min_eq_left hx]
    exact Real.le_sqrt_of_sq_le (by linarith)

variable (A B C : τ → Matrix ι ι 𝕜)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
include hid

theorem signed_spectral :
    (Fintype.card ι : ℝ)^3 ≤ ∑ t, ∑ i,
      min 1 ((growth (A t) (B t) (C t) * sigma (A t) i + gain (A t) (B t) (C t) i)/2) := by
  simpa only [a_norm,c_norm,mul_one,weights,gain] using
    signed A B C (fun t => a (A t)) (fun t => c (A t)) hid (fun t => expansion (A t))

/-- The factor 2 on the left comes from the signed reflection bound.
The large singular values cost at most 2/δ² per term. On the small
directions the trace can contribute at most δ times the growth. -/
theorem tail_charge (δ : ℝ) (hd : 0 < δ) :
    2 * (Fintype.card ι : ℝ)^3 ≤
      (Fintype.card τ : ℝ) * (2/δ^2) + δ * (∑ t, weights A B C t) +
        ∑ t, ∑ i, charge δ (A t) (B t) (C t) i := by
  have h := mul_le_mul_of_nonneg_left (signed_spectral A B C hid) (by norm_num : (0:ℝ) ≤ 2)
  rw [Finset.mul_sum] at h
  refine h.trans ((sum_le_sum (s:=univ)
    (fun t _ => per_term δ hd (A t) (B t) (C t))).trans_eq ?_)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rfl

theorem tail_nuclear (δ : ℝ) (hd : 0 < δ) :
    2 * (Fintype.card ι : ℝ)^3 ≤
      (Fintype.card τ : ℝ) * (2/δ^2) + δ * (∑ t, weights A B C t) +
        ∑ t, weights A B C t * ∑ i ∈ univ.filter (fun i => sigma (A t) i ≤ δ), sigma (A t) i := by
  refine (tail_charge A B C hid δ hd).trans (add_le_add le_rfl ?_)
  refine sum_le_sum fun t _ => ?_
  rw [sum_filter,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold charge weights
  split
  · exact min_le_right _ _
  · rw [mul_zero]

/-- Joint product bound on the growth and the cumulative Schatten
one-half quasi-norm of the normalized factors. -/
theorem spectral_spread :
    (Fintype.card ι : ℝ)^6 ≤
      (∑ t, weights A B C t) * ∑ t, half (A t) := by
  simpa only [a_norm,c_norm,mul_one,weights,half,growth] using
    spread A B C (fun t => a (A t)) (fun t => c (A t)) hid (fun t => expansion (A t))

/-- Stronger asymptotic constant when the cutoff permits both head
and signed trace losses to be small compared with n³. -/
theorem spectral_spread_sharp (δ : ℝ) (hd : 0 < δ) :
    (max (2 * (Fintype.card ι : ℝ)^3 - (Fintype.card τ : ℝ) * (2/δ^2) -
      δ * (∑ t, weights A B C t)) 0)^2 ≤
        2 * (∑ t, weights A B C t) * ∑ t, half (A t) := by
  have h := tail_charge A B C hid δ hd
  have hx := sum_le_sum (s:=univ) fun t _ => charge_sqrt δ (A t) (B t) (C t)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun t => Real.sqrt (2*growth (A t) (B t) (C t)))
    (fun t => ∑ i, Real.sqrt (sigma (A t) i))
  have hg (t : τ) : 0 ≤ 2 * growth (A t) (B t) (C t) := by unfold growth; positivity
  simp only [Real.sq_sqrt (hg _),← Finset.mul_sum] at hc
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) hc
  apply max_le
  · linarith only [h,hx]
  · exact sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

#print axioms signed_spectral
#print axioms tail_charge
#print axioms tail_nuclear
#print axioms spectral_spread
#print axioms spectral_spread_sharp
end
end GrowthTurn
