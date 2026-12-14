import GrowthChainFixed

/-! A small vertex cover must contain high-cost labels after clipping. -/
namespace GrowthChain
open GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)

theorem flow_weight (hp : Proj P) (hq : Proj Q) (_hr : Proj R) {k : ℝ} (_hk : 0 ≤ k)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (t : τ) :
    ∑ s, flow A B C P Q R t s ≤ mass A B C P Q R t * k := by
  let X := direction P (A t)
  let Y := direction Q (B t)
  let Z := direction R (C t)
  let g (s) := growth (A s) (B s) (C s)
  let a (s) := corr X (A s)
  let b (s) := corr Y (B s)
  let c (s) := corr Z (C s)
  let m := mass A B C P Q R t
  have hm : 0 ≤ m := by unfold m mass growth; positivity
  have ha : ∑ s, g s * (a s)^2 ≤ k := hA X (fixed P hp _) (unit_le _)
  have hb : ∑ s, g s * (b s)^2 ≤ k := by
    simpa only [g,growth,mul_comm,mul_left_comm,mul_assoc,b] using hB Y (fixed Q hq _) (unit_le _)
  have hl : ∑ s, g s*(a s*b s*c s) ≤ k := by
    have hh : ∑ s, g s*(a s*b s*c s) ≤ ∑ s, (g s*(a s)^2+g s*(b s)^2)/2 := by
      refine sum_le_sum fun s _ => ?_
      have hc : a s*b s*c s ≤ a s*b s :=
        mul_le_of_le_one_right (by unfold a b corr; positivity) (corr_le Z _ (unit_le _))
      have he := mul_le_mul_of_nonneg_left
        (show a s*b s*c s ≤ ((a s)^2+(b s)^2)/2 by nlinarith [sq_nonneg (a s-b s)])
        (show 0 ≤ g s by unfold g growth; positivity)
      linarith only [he]
    rw [← sum_div,sum_add_distrib] at hh
    linarith only [ha,hb,hh]
  have hw : ∑ s, flow A B C P Q R t s ≤ m*k := by
    simp only [flow_eq,← mul_sum]
    exact mul_le_mul_of_nonneg_left hl hm
  exact hw

theorem cover_weight (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 ≤ c) (hd : 1+3*u*k ≤ d)
    (hA : Bounded A B C P k) (hB : Bounded B C A Q k) (hC : Bounded C A B R k)
    (J : Finset τ) (h : ∀ t, t ∉ J → ∀ s, s ∉ J → ¬strong A B C P Q R c d u t s) :
    (d-1-3*u*k)*(score A B C P Q R - d*r - c*(∑ t, growth (A t) (B t) (C t))) ≤
      k * (∑ s ∈ J, mass A B C P Q R s) := by
  let z := d-1-3*u*k
  let g (t) := growth (A t) (B t) (C t)
  let v := value A B C P Q R
  let m := mass A B C P Q R
  have hz : 0 ≤ z := by unfold z; linarith
  have hd0 : 0 ≤ d := (show 0 ≤ 1+3*u*k by positivity).trans hd
  have he (t) : z*(v t-d-c*g t) ≤ ∑ s ∈ J, flow A B C P Q R t s := by
    have hg : 0 ≤ c*g t := by unfold g growth; positivity
    by_cases hw : d+c*g t < v t
    · have hv : v t ≤ m t := GrowthCut.tri _ _ _
      have hm : 0 ≤ m t := by unfold m mass growth; positivity
      have hh := mul_le_mul_of_nonneg_left (show v t-d-c*g t ≤ m t by linarith) hz
      by_cases hj : t ∈ J
      · have hu' : z ≤ m t := by unfold z; nlinarith
        refine hh.trans ((mul_le_mul_of_nonneg_right hu' hm).trans ?_)
        rw [← sq,show m t^2 = flow A B C P Q R t t from (flow_diag _ _ _ _ _ _ hp hq hr t).symm]
        exact single_le_sum (f:=flow A B C P Q R t) (fun s _ => flow_nn _ _ _ _ _ _ t s) hj
      · have ha : z ≤ m t-1-3*u*k := by unfold z; linarith
        refine hh.trans ((mul_le_mul_of_nonneg_right ha hm).trans ?_)
        rw [mul_comm]
        exact pressure A B C P Q R hid hp hq hr hu hA hB hC J t
          (fun s hs hed => h t hj s hs ⟨hw,hed⟩)
    · exact (mul_nonpos_of_nonneg_of_nonpos hz (by linarith)).trans
        (sum_nonneg fun s _ => flow_nn _ _ _ _ _ _ t s)
  have hh := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_comm r, sum_comm] at hh
  refine hh.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp_rw [flow_symm A B C P Q R hp hq hr _ s]
  rw [mul_comm k]
  exact flow_weight _ _ _ _ _ _ hp hq hr hk hA hB s

def tailCost (b : ℝ) :=
  ∑ t, max 0 (mass A B C P Q R t - b)

theorem tail_charge (b : ℝ) (J : Finset τ) :
    ∑ t ∈ J, mass A B C P Q R t ≤ J.card*b + tailCost A B C P Q R b := by
  calc
    _ ≤ ∑ t ∈ J, (b + max 0 (mass A B C P Q R t - b)) := by
      exact sum_le_sum fun t _ => by linarith only [le_max_right (0:ℝ) (mass A B C P Q R t - b)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (sum_le_univ_sum_of_nonneg fun _ => le_max_left _ _)

/-- Trading the maximum weight assumption for an explicit excess budget. -/
theorem tail_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G b : ℝ} (hG : 0 < G) (hg : γ ≤ G) (hr : 0 < r) (hs : 32*r ≤ n^3)
    (hb : 0 ≤ b) :
    let k := 8*G/n^2
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*k)
    let P := low A B C k
    let Q := low B C A k
    let H := low C A B k
    ∀ m : ℕ, 1024*G*r*(2*m*b + tailCost A B C P Q H b) < n^8 →
      Pairs (strong A B C P Q H c d u) m := by
  intro k c d u P Q H
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 2 ≤ d := by
    rw [show d = _ from rfl,le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have he : 3*u*k=(d-1)/2 := by
    change 3*((d-1)/(6*k))*k=_
    field_simp
    ring
  have h1 : γ ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  obtain ⟨hp,htp,_,hA⟩ := low_spec A B C hk h1
  obtain ⟨hq,htq,_,hB⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using h1)
  obtain ⟨hh,hth,_,hC⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using h1)
  have ht : 5*n^3/8 ≤ score A B C P Q H := by
    refine le_trans ?_ (retain A B C P Q H hid hp hq hh)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,hth]) (by positivity)
  have h2 : d*r=n^3/16 := by unfold d; field_simp
  have h3 : c*γ ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg hc).trans_eq (by unfold c; field_simp)
  intro m hm
  let e := tailCost A B C P Q H b
  have hv : 2*(m:ℝ)*(k*b) < d/4*(n^3/2)-k*e := by
    change 1024*G*r*(2*m*b + e) < n^8 at hm
    unfold k d
    field_simp
    linarith only [hm]
  refine matching_of_cover _ (by positivity) ?_ m hv
  intro J hJ
  have hx := cover_weight A B C P Q H hid hp hq hh hk.le hu hc
    (by linarith only [he,hd] : 1+3*u*k ≤ d) hA hB hC J hJ
  have hy : d/4*(n^3/2) ≤ (d-1-3*u*k)*(score A B C P Q H - d*r - c*γ) :=
    mul_le_mul (by linarith only [hd,he]) (by linarith only [ht,h2,h3])
      (by positivity) (by linarith only [he,hd])
  have hz := mul_le_mul_of_nonneg_left (tail_charge A B C P Q H b J) hk.le
  unfold e
  linarith only [hx,hy,hz]

#print axioms cover_weight
#print axioms tail_budget
end
end GrowthChain
