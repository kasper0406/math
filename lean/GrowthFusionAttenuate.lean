import GrowthFusionStretch

/-! Any collection of label penalties is absorbed at its original
weighted mean, up to one universal factor. -/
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


omit [DecidableEq ι] in
theorem mean (μ : D → ℝ) (hm : Balanced μ 1) (hm' : ∀ p, 0 ≤ μ p)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hc : ∑ i, c i = 0)
    (r : ℤ) :
    n^2 * ((r:ℝ)-3) ≤ ∑ p, μ p * ((freq a b c r p).toNat : ℝ) := by
  have he := GrowthJoint.Fejer.marginals μ hm (-a) (-b) (-c) (r-3)
  simp only [Fintype.card_prod,Nat.cast_mul,Pi.neg_apply,sum_neg_distrib,ha,hb,hc,neg_zero,add_zero,
    mul_zero,sub_zero,mul_one] at he
  rw [sq,← he]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hm' p)
  apply le_trans _ (show (freq a b c r p:ℝ) ≤ ((freq a b c r p).toNat:ℝ) by
    exact_mod_cast Int.self_le_toNat _)
  simp only [freq,charge,Pi.neg_apply,Int.cast_add]
  linarith only [Int.lt_floor_add_one (a p.1),Int.lt_floor_add_one (b p.2.1),
    Int.lt_floor_add_one (c p.2.2)]

def avg (u : τ → ℝ) := (∑ t, g t * u t) / n^3

def atten (u : τ → ℝ) (x : τ → ℝ) (i : τ) :=
  x i * exp (avg A B C u - u i)

omit [Fintype τ] in
include hX hY hZ in
theorem termwise (hx : Spectra L X a) (hy : Spectra M Y b) (hz : Spectra N Z c)
    (r : ℤ) (t : τ) (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (hr : (r:ℝ) ≤ v+5) :
    (∑ p, GrowthTriple.atom A B C X Y Z t p * ((freq a b c r p).toNat : ℂ)).re ≤
      g t*u/n + 4*exp 6 * (cost A B C L M N t * exp (v-u))/n := by
  have hh := ramp (by unfold cost; positivity)
    (basic a b c _ _ (GrowthTriple.phase A B C X Y Z hX hY hZ t) r)
    (tilted A B C L M N X Y Z a b c hX hY hZ hx hy hz t r) ⌊u⌋₊
  apply (Complex.re_le_norm _).trans (hh.trans _)
  apply add_le_add
  · rw [← mul_div_assoc,mul_comm (⌊u⌋₊:ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le hu) (by unfold growth; positivity)) (by positivity)
  have he : exp (-(⌊u⌋₊:ℝ))*exp r ≤ exp 6 * exp (v-u) := by
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [Nat.lt_floor_add_one u,hr])
  calc
    _ = exp (-(⌊u⌋₊:ℝ))*exp r * (4*cost A B C L M N t/n) := by ring
    _ ≤ exp 6 * exp (v-u) * (4*cost A B C L M N t/n) :=
      mul_le_mul_of_nonneg_right he (by unfold cost; positivity)
    _ = _ := by ring

include hid in
theorem attenuated (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
    (hn : 0 < n) (u : τ → ℝ) (hu : ∀ t, 0 ≤ u t) :
    n^3 / (4*exp 6) ≤ ∑ t, atten A B C u (cost A B C L M N) t := by
  obtain ⟨P,a',hP,ha,hx⟩ := spectral L hL
  obtain ⟨Q,b',hQ,hb,hy⟩ := spectral M hM
  obtain ⟨R,c',hR,hc,hz⟩ := spectral N hN
  let v := avg A B C u
  let r := ⌈v+4⌉
  have hr : (r:ℝ) ≤ v+5 := by unfold r; linarith only [Int.ceil_lt_add_one (v+4)]
  have hs : v+4 ≤ (r:ℝ) := Int.le_ceil _
  have hh := sum_le_sum (s:=univ) fun t _ =>
    termwise A B C L M N P Q R a' b' c' hP hQ hR hx hy hz r t (u t) (hu t) v hr
  rw [← Complex.re_sum,sum_comm (s:=univ)] at hh
  simp only [← sum_mul,GrowthTriple.exactness _ _ _ _ _ _ hid,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.natCast_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  have hm := mean a' b' c' (mass P Q R) (GrowthTriple.marginals P Q R hP hQ hR hn)
    (fun p => by unfold mass; positivity) ha hb hc r
  have hl := hm.trans hh
  rw [sum_add_distrib,← sum_div,← sum_div,← mul_sum,← add_div,le_div_iff₀ hn] at hl
  have h0 : v*n^3 = ∑ t, g t * u t := div_mul_cancel₀ _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 4*exp 6),mul_comm]
  change n^3 ≤ 4*exp 6*(∑ t, cost A B C L M N t * exp (v-u t))
  linarith only [h0,hl,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ n^3)]

#print axioms termwise
#print axioms attenuated
end
end GrowthFusion.Filter
