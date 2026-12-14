import GrowthFusionGroups

/-! Simultaneous discounts at the level of products and at the level
of a fixed partition into groups. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section

open Matrix GrowthTriple GrowthFilter GrowthExact
open scoped Matrix.Norms.Frobenius
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N X Y Z : Matrix (ι × ι) (ι × ι) ℂ) (a b c : (ι × ι) → ℝ)
  (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))

variable {σ : Type} [Fintype σ] [DecidableEq σ] (P : τ → σ) (B0 : σ → ℝ)
local notation "fiber" => (fun s => univ.filter (fun t => P t = s))


def budget (u : τ → ℝ) (w : σ → ℝ) :=
  ((∑ t, 3*g t*u t) + ∑ s, B0 s*w s)/n^3

def discount (u : τ → ℝ) (w : σ → ℝ) (x : τ → ℝ) (t : τ) :=
  x t * exp (budget A B C B0 u w - w (P t) - u t)

include hX hY hZ in
theorem blocks (hr : Response A B C P B0) (r : ℤ)
    (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∑ t, (kernelTerm A B C X Y Z a b c r ⌊w (P t)⌋₊ t).re) ≤ (∑ s, B0 s*w s)/n := by
  let f := fun t => (kernelTerm A B C X Y Z a b c r ⌊w (P t)⌋₊ t).re
  have he : ∑ t, f t = ∑ s, ∑ t ∈ fiber s, f t := by
    simp only [sum_filter]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun s t => if P t=s then f t else 0)]
    simp
  change (∑ t, f t) ≤ _
  rw [he,sum_div]
  refine sum_le_sum fun s _ => le_trans ?_
    (block A B C X Y Z a b c hX hY hZ P B0 hr r s (w s) (hw s))
  refine le_of_eq (sum_congr rfl fun t ht => ?_)
  unfold f
  rw [(mem_filter.mp ht).2]

include hid in
theorem discounted (hr : Response A B C P B0)
    (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
    (hn : 0 < n) (u : τ → ℝ) (hu : ∀ t, 0 ≤ u t) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    n^3 / (12*exp 7) ≤ ∑ t, discount A B C P B0 u w (cost A B C L M N) t := by
  obtain ⟨O,a',hO,ha,hx⟩ := spectral L hL
  obtain ⟨Q,b',hQ,hb,hy⟩ := spectral M hM
  obtain ⟨R,c',hR,hc,hz⟩ := spectral N hN
  let v := budget A B C B0 u w
  let r := ⌈v+4⌉
  have hr' : (r:ℝ) ≤ v+5 := by unfold r; linarith only [Int.ceil_lt_add_one (v+4)]
  have hs : v+4 ≤ (r:ℝ) := Int.le_ceil _
  have hh := sum_le_sum (s:=univ) fun t _ => paid A B C L M N O Q R a' b' c' hO hQ hR
    hx hy hz r t (u t) (hu t) (w (P t)) v hr'
  unfold pair at hh
  rw [← Complex.re_sum,sum_comm (s:=univ)] at hh
  simp only [← sum_mul,GrowthTriple.exactness _ _ _ _ _ _ hid,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.natCast_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  have hm := mean a' b' c' (mass O Q R) (GrowthTriple.marginals O Q R hO hQ hR hn)
    (fun p => by unfold mass; positivity) ha hb hc r
  have hl := hm.trans hh
  rw [sum_add_distrib,sum_add_distrib] at hl
  have hk := hl.trans (add_le_add (blocks A B C O Q R a' b' c' hO hQ hR P B0 hr r w hw) le_rfl)
  rw [← sum_div,← sum_div,← mul_sum,← add_div,← add_div,le_div_iff₀ hn] at hk
  have h0 : v*n^3 = (∑ t, 3*g t*u t) + ∑ s, B0 s*w s := div_mul_cancel₀ _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 12*exp 7),mul_comm]
  change n^3 ≤ 12*exp 7*(∑ t, cost A B C L M N t * exp (v-w (P t)-u t))
  linarith only [h0,hk,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ n^3)]

#print axioms discounted
end
end GrowthFusion.Filter
