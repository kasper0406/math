import GrowthChordSignal
import GrowthAlgorithm
import GrowthFront
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale-free spectral concentration on the two input lists of an
exact bilinear multiplication algorithm. -/
namespace GrowthChord
open Matrix GrowthExact Filter
open scoped Matrix.Norms.Frobenius
noncomputable section

private theorem scale {x d G ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hd : d ≤ x^(9/4+ε/4)) (hg : G ≤ x^(3+ε/4)) :
    Real.sqrt (x^(-1-ε)*x)*G+d/x^(-3/4+ε) ≤ 2*x^(-ε/4)*x^3 := by
  have hp : 0 < x := by linarith
  have h₁ : Real.sqrt (x^(-1-ε)*x)*G ≤ x^(-ε/4)*x^3 := by
    refine (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans_eq ?_
    have he : x^(-1-ε)*x = x^(-ε) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hp,show -1-ε+1 = -ε by ring]
    rw [he,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp,
      ← Real.rpow_natCast x 3,← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have h₂ : d/x^(-3/4+ε) ≤ x^(-ε/4)*x^3 := by
    refine (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ x^(-3/4+ε))).trans ?_
    rw [← Real.rpow_sub hp,← Real.rpow_natCast x 3,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  linarith only [h₁,h₂]

theorem algorithm {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (A B O : τ → Matrix ι ι 𝕜) (h : GrowthAlgorithm.Computes A B O)
    {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ (Fintype.card ι : ℝ))
    (hr : (Fintype.card τ : ℝ) ≤ (Fintype.card ι : ℝ)^(9/4+ε/4))
    (hg : (∑ t, ‖A t‖*‖B t‖*‖O t‖) ≤ (Fintype.card ι : ℝ)^(3+ε/4)) :
    let x := (Fintype.card ι : ℝ)
    let S := band (raw A B) (x^(-1-ε)) (x^(-3/4+ε))
    (1-2*x^(-ε/4))*x^3 ≤ ∑ t ∈ S, signal A B t ∧
    (1-2*x^(-ε/4))*x^2 ≤ S.card := by
  intro x S
  let C := fun t => (O t)ᵀ
  have hid := GrowthFront.rotate B C A (GrowthFront.rotate A B C (GrowthAlgorithm.coefficients A B O h))
  have hx : 0 < x := zero_lt_one.trans_le hn
  have hc : ∑ t, growth (C t) (A t) (B t) ≤ x^(3+ε/4) := by
    simpa only [C,growth,mul_comm,mul_left_comm,mul_assoc,frobenius_norm_transpose] using hg
  have hb : 0 < x^(-3/4+ε) := by positivity
  have hl := signal_gap C A B hid (x^(-1-ε)) hb
  have hi := scale hn hε hr hc
  have hf : (1-2*x^(-ε/4))*x^3 ≤ ∑ t ∈ S, signal A B t := by
    unfold S
    linarith only [hl,hi]
  have hw := Finset.sum_le_sum (s:=S) (fun t _ => ((signal_bounds C A B hid).1 t).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hw
  refine ⟨hf,?_⟩
  apply le_of_mul_le_mul_left _ hx
  linarith only [hf,hw]

/-- A gap in the overlap of the two input lists with the target suffices,
even if many additional modes lie in the same interval. -/
theorem signal_penalty {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (A B O : τ → Matrix ι ι 𝕜) (h : GrowthAlgorithm.Computes A B O)
    (hn : 0 < (Fintype.card ι : ℝ)) (hr : 0 < (Fintype.card τ : ℝ))
    (δ : ℝ) :
    let d := (Fintype.card ι : ℝ)
    let S := band (raw A B) (d^(-1-2*δ)) (4*Fintype.card τ/d^3)
    (∑ t ∈ S, signal A B t) ≤ d^3/2 →
    d^(3+δ) ≤ 4*(∑ t, ‖A t‖*‖B t‖*‖O t‖) := by
  intro d S hf
  let C := fun t => (O t)ᵀ
  let b := 4*(Fintype.card τ:ℝ)/d^3
  have hb : 0 < b := by unfold b d; positivity
  have hs : (Fintype.card τ:ℝ)/b = d^3/4 := by unfold b d; field_simp
  have hid := GrowthFront.rotate B C A (GrowthFront.rotate A B C (GrowthAlgorithm.coefficients A B O h))
  have hl := signal_gap C A B hid (d^(-1-2*δ)) hb
  have hd : 0 < d := hn
  have he : Real.sqrt (d^(-1-2*δ)*d) = d^(-δ) := by
    conv_lhs => arg 1; rhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd,Real.sqrt_eq_rpow,← Real.rpow_mul hd.le]
    congr 1
    ring
  rw [hs,he] at hl
  have hv : (∑ t, growth (C t) (A t) (B t)) = ∑ t, ‖A t‖*‖B t‖*‖O t‖ := by
    simp only [C,growth,mul_comm,mul_left_comm,mul_assoc,frobenius_norm_transpose]
  rw [hv] at hl
  apply le_of_mul_le_mul_left _ (show 0 < d^(-δ) by positivity)
  rw [← Real.rpow_add hd,show -δ+(3+δ) = ((3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  linarith only [hf,hl]

#print axioms signal_penalty

variable {J : Type} {l : Filter J} {K : J → Type} [∀ j, RCLike (K j)]
    {I T : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Fintype (T j)]
    [∀ j, DecidableEq (T j)]
    (A B O : ∀ j, T j → Matrix (I j) (I j) (K j))
    (h : ∀ᶠ j in l, GrowthAlgorithm.Computes (A j) (B j) (O j))
    (hx : Tendsto (fun j => (Fintype.card (I j) : ℝ)) l atTop)
local notation "x" => (fun j => (Fintype.card (I j) : ℝ))
local notation "R" => (fun j => (Fintype.card (T j) : ℝ))

include h hx in
theorem family
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, R j ≤ x j ^ (9/4+ε))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
      (∑ t, ‖A j t‖*‖B j t‖*‖O j t‖) ≤ x j ^ (3+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
      let S := band (raw (A j) (B j)) (x j ^ (-1-ε)) (x j ^ (-3/4+ε))
      (1-2*x j ^ (-ε/4))*x j ^ 3 ≤ ∑ t ∈ S, signal (A j) (B j) t ∧
      (1-2*x j ^ (-ε/4))*x j ^ 2 ≤ S.card := by
  intro ε he
  filter_upwards [h,hx.eventually (eventually_ge_atTop 1),hr (ε/4) (by positivity),
    hg (ε/4) (by positivity)] with j hj hn hR hG
  exact algorithm _ _ _ hj he hn hR hG

#print axioms family
#print axioms algorithm
end
end GrowthChord
