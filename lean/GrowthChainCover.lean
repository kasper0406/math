import GrowthChainCharge

/-! A stronger necessary size for a vertex cover under one fixed triple. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R
local notation "m" => mass A B C P Q R

theorem cover_row (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d δ : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hd : 1+3*u*k < d) (hs : k*δ^3 ≤ c*(d-1-3*u*k))
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (J : Finset τ) (h : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s)
    (t : τ) (hw : d+c*g t < v t) :
    k*δ^2 ≤ ∑ s ∈ J, charge A B C P Q R k t s := by
  have ht : d+c*g t < m t := hw.trans_le (GrowthCut.tri _ _ _)
  have hg : 0 ≤ g t := by unfold growth; positivity
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have hm : d < m t := (le_add_of_nonneg_right (mul_nonneg hc hg)).trans_lt ht
  have he : m t * (m t - 1 - 3*u*k) ≤ ∑ s ∈ J, flow A B C P Q R t s := by
    by_cases hj : t ∈ J
    · have h' : m t - 1 - 3*u*k ≤ m t := by nlinarith
      refine (mul_le_mul_of_nonneg_left h' (hd0.trans hm).le).trans ?_
      rw [← sq,← flow_diag _ _ _ _ _ _ hp hq hr]
      exact single_le_sum (f:=flow A B C P Q R t) (fun s _ => flow_nn _ _ _ _ _ _ t s) hj
    exact pressure A B C P Q R hid hp hq hr hu hA hB hC J t
      (fun s hs hed => h t hj s hs ⟨hw,hed⟩)
  by_contra! hsmall
  have hl := he.trans (small_charge A B C P Q R hk hδ J t hsmall)
  have h₁ := mul_le_mul_of_nonneg_left hs hg
  have h₂ := mul_lt_mul_of_pos_right
    ((le_add_of_nonneg_left hd0.le).trans_lt ht) (show 0 < d-1-3*u*k by linarith only [hd])
  have h₃ := mul_lt_mul_of_pos_left hm (hd0.trans hm)
  linarith only [hl,h₁,h₂,h₃]

theorem cover_bound (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d δ : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hd : 1+3*u*k < d) (hs : k*δ^3 ≤ c*(d-1-3*u*k))
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (J : Finset τ) (h : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s) :
    δ^2*(score A B C P Q R - d*r - c*(∑ t, g t)) ≤ J.card*(3*k) := by
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have he (t) : k*δ^2*(v t-d-c*g t) ≤ ∑ s ∈ J, g t * charge A B C P Q R k t s := by
    have hg : 0 ≤ g t := by unfold growth; positivity
    rw [← mul_sum]
    by_cases hw : d+c*g t < v t
    · have ha := cover_row A B C P Q R hid hp hq hr hk hu hc hδ hd hs hA hB hC J h t hw
      have hh : m t ≤ g t := by
        have h₁ := contract _ hp.1 hp.2 (A t)
        have h₂ := contract _ hq.1 hq.2 (B t)
        have h₃ := contract _ hr.1 hr.2 (C t)
        dsimp only [mass,growth]
        gcongr
      have hv : v t ≤ m t := GrowthCut.tri _ _ _
      have hx : v t - d - c*g t ≤ g t := by linarith only [hh,hv,hd0,mul_nonneg hc hg]
      exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left ha hg))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hw])).trans
      (mul_nonneg hg (sum_nonneg fun s _ => charge_nn _ _ _ _ _ _ hk.le t s))
  have hl := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_comm r,sum_comm] at hl
  have hh := sum_le_sum (s:=J) (fun s _ =>
    charge_bound A B C P Q R hp hq hr hk.le hA hB hC s)
  rw [sum_const,nsmul_eq_mul] at hh
  have hv : (∑ t, v t) = score A B C P Q R := rfl
  rw [hv] at hl
  apply le_of_mul_le_mul_left _ hk
  linarith only [hl,hh]

#print axioms cover_row
#print axioms cover_bound
end
end GrowthChain
