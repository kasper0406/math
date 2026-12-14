import GrowthChain

/-! A vertex cover incurs costs on two weighted legs and one unweighted leg. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def charge (k : ℝ) (t s : τ) :=
  g s * (raw P (A t) (A s))^2 + g s * (raw Q (B t) (B s))^2 + k * (raw R (C t) (C s))^2

omit [Fintype τ] in
theorem charge_nn {k : ℝ} (hk : 0 ≤ k) (t s : τ) :
    0 ≤ charge A B C P Q R k t s := by unfold charge growth; positivity

theorem weighted (hp : Proj P) {k : ℝ} (hk : 0 ≤ k) (hA : Bounded A B C P k) (s : τ) :
    ∑ t, g t * (g s*(raw P (A t) (A s))^2) ≤ k^2 := by
  simp only [mul_left_comm _ (g s) _,← mul_sum]
  have hw := mul_le_mul_of_nonneg_left (raw_bound A B C P hp hA s)
    (show 0 ≤ g s by unfold growth; positivity)
  have he := mul_le_mul_of_nonneg_left (clipped A B C P hp hA s) hk
  linarith only [hw,he]

theorem unweighted (hp : Proj P) {k : ℝ} (hk : 0 ≤ k) (hA : Bounded A B C P k) (s : τ) :
    ∑ t, g t * (k*(raw P (A t) (A s))^2) ≤ k^2 := by
  simp only [mul_left_comm _ k _,← mul_sum]
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ hk
  have hh := (contract _ hp.1 hp.2 (unitFactor (A s))).trans (unit_le _)
  exact (raw_bound A B C P hp hA s).trans
    (mul_le_of_le_one_right hk (pow_le_one₀ (norm_nonneg _) hh))

theorem charge_bound (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k : ℝ} (hk : 0 ≤ k) (hA : Bounded A B C P k)
    (hB : Bounded B C A Q k) (hC : Bounded C A B R k) (s : τ) :
    ∑ t, g t * charge A B C P Q R k t s ≤ 3*k^2 := by
  have ha := weighted A B C P hp hk hA s
  have hb : ∑ t, g t * (g s*(raw Q (B t) (B s))^2) ≤ k^2 := by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using weighted B C A Q hq hk hB s
  have hc : ∑ t, g t * (k*(raw R (C t) (C s))^2) ≤ k^2 := by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using unweighted C A B R hr hk hC s
  simp only [charge,mul_add,sum_add_distrib]
  linarith only [ha,hb,hc]

omit [Fintype τ] in
theorem small_charge {k δ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ)
    (J : Finset τ) (t : τ)
    (h : ∑ s ∈ J, charge A B C P Q R k t s < k*δ^2) :
    ∑ s ∈ J, flow A B C P Q R t s ≤ g t * (k*δ^3) := by
  refine le_trans (b:=(g t * δ)*(∑ s ∈ J, charge A B C P Q R k t s)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    let a := raw P (A t) (A s)
    let b := raw Q (B t) (B s)
    let e := raw R (C t) (C s)
    have he : e ≤ δ := by
      have hh := (single_le_sum (f:=charge A B C P Q R k t)
        (fun s _ => charge_nn _ _ _ _ _ _ hk.le t s) hs).trans h.le
      have ht : k*e^2 ≤ k*δ^2 := (le_add_of_nonneg_left
        (by unfold growth; positivity : 0 ≤ g s*a^2 + g s*b^2)).trans hh
      exact le_of_sq_le_sq (le_of_mul_le_mul_left ht hk) hδ
    have hab : a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
    rw [flow_raw,charge]
    have hag : 0 ≤ g s := by unfold growth; positivity
    have hu := mul_le_mul hab he (show 0 ≤ e from raw_nn _ _ _) (by positivity)
    have hv := mul_le_mul_of_nonneg_left hu hag
    have hw := mul_nonneg hδ (mul_nonneg hk.le (sq_nonneg e))
    rw [mul_assoc (g t)]
    apply mul_le_mul_of_nonneg_left _ (by unfold growth; positivity)
    change g s*(a*b*e) ≤ δ*(g s*a^2+g s*b^2+k*e^2)
    linarith only [hv,hw]
  · exact (mul_le_mul_of_nonneg_left h.le (by unfold growth; positivity)).trans_eq (by ring)

#print axioms small_charge
#print axioms charge_bound
end
end GrowthChain
