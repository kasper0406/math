import GrowthLensBand

/-! A sparse proxy for a restricted coupling can force a growth penalty.
The test can be evaluated from the two input lists alone. -/
namespace GrowthLens
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "r" => (Fintype.card τ : ℝ)

def responseGram (i j : τ) : 𝕜 :=
  let X := (Y*basis Y)ᴴ * T
  (X*Xᴴ) i j / ((raw B C i * raw B C j : ℝ) : 𝕜)

def mismatch (J : Finset τ) (H : Matrix τ τ 𝕜) :=
  ∑ i ∈ J, ∑ j ∈ J, ‖responseGram B C i j - modes Y H i j‖^2

theorem responseGram_eq (W : Matrix τ (ι × ι) 𝕜) (hw : Y * W = T) (i j : τ)
    (hi : 0 < raw B C i) (hj : 0 < raw B C j) :
    responseGram B C i j = modes Y (W*Wᴴ) i j := by
  let V := (basis Y)ᴴ * W
  have he : modes Y (W*Wᴴ) = V*Vᴴ := by
    unfold V
    rw [modes,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc]
  have hn := RCLike.ofReal_ne_zero (K:=𝕜) |>.mpr (mul_pos hi hj).ne'
  unfold responseGram
  dsimp only
  rw [div_eq_iff hn,he,← hw,transformed]
  change ((diagonal (fun t => (raw B C t : 𝕜)) * V) *
    (diagonal (fun t => (raw B C t : 𝕜)) * V)ᴴ) i j = _
  have hh : (diagonal (fun t => (raw B C t : 𝕜)))ᴴ = diagonal (fun t => (raw B C t : 𝕜)) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [RCLike.star_def]
    simp [conjTranspose_apply,h,Ne.symm h]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ V Vᴴ,hh,
    mul_diagonal,diagonal_mul,RCLike.ofReal_mul]
  ring

theorem mismatch_eq (W : Matrix τ (ι × ι) 𝕜) (hw : Y * W = T)
    (J : Finset τ) (hp : ∀ i ∈ J, 0 < raw B C i) (H : Matrix τ τ 𝕜) :
    mismatch B C J H = inside Y J (W*Wᴴ-H) := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [responseGram_eq B C W hw i j (hp i hi) (hp j hj),
    show modes Y (W*Wᴴ-H) = modes Y (W*Wᴴ) - modes Y H from by
      rw [modes,modes,modes,Matrix.mul_sub,Matrix.sub_mul],Matrix.sub_apply]

variable (A : τ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "γ" => (∑ t, g t)
local notation "W₀" => rows A g

theorem window (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (H : Matrix τ τ 𝕜) :
    let J := band (raw B C) a b
    n^4 ≤ (∑ p : τ × τ, min 1 (2 * ‖H p.1 p.2‖)) + b^2 * mismatch B C J H +
      2 * leak Y J H + 4*n*(Real.sqrt (a*n) * γ + r/b) := by
  intro J
  have hw : Y * W₀ = T := exact_frame A B C (fun _ => 1) g hid (fun _ => one_mul _)
  have he : (Y * W₀)ᴴ * (Y * W₀) = (n:𝕜) • (1 : Matrix (ι × ι) (ι × ι) 𝕜) := by
    rw [hw,target_gram]
  have hp (i) (hi : i ∈ J) : 0 < raw B C i := lt_of_le_of_lt ha (mem_filter.mp hi).2.1
  have hl (i) (hi : i ∈ J) : eig Y i ≤ b := (mem_filter.mp hi).2.2
  have hm := discrepancy Y J H (W₀ * W₀ᴴ) hl
  rw [← mismatch_eq B C W₀ hw J hp H, Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc Y W₀ W₀ᴴ,Matrix.mul_assoc (Y*W₀),← conjTranspose_mul,hw] at hm
  have hc := leak_bound Y J W₀ he
  have hsig : (∑ i ∈ Jᶜ, eig Y i * mass Y W₀ i) ≤ Real.sqrt (a*n) * γ + r/b := by
    have hg := signal_gap A B C hid a hb
    have hs := (signal_bounds A B C hid).2.1
    rw [← sum_add_sum_compl J] at hs
    change (∑ i ∈ Jᶜ, raw B C i * mass Y W₀ i) ≤ _
    simp_rw [← signal_eq A B C hid]
    linarith only [hs,hg]
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hsig (by positivity))
  linarith only [stable B C B C H,hm,hc']

def test (a b : ℝ) (H : Matrix τ τ 𝕜) :=
  let J := band (raw B C) a b
  (∑ p : τ × τ, min 1 (2 * ‖H p.1 p.2‖)) + b^2 * mismatch B C J H + 2 * leak Y J H

theorem penalty (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hn : 0 < n) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (H : Matrix τ τ 𝕜)
    (ht : test B C a (16*r/n^3) H ≤ n^4/2) : n^5 ≤ 256*a*γ^2 := by
  let b := 16*r/n^3
  have hb : 0 < b := by unfold b; positivity
  have hw : n^4 ≤ test B C a b H + 4*n*(Real.sqrt (a*n) * γ + r/b) :=
    window B C A hid ha hb H
  rw [show r/b = n^3/16 from by unfold b; field_simp] at hw
  change test B C a b H ≤ n^4/2 at ht
  have hh : n^3 ≤ 16 * (Real.sqrt (a*n) * γ) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hw,ht]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

#print axioms penalty
#print axioms responseGram_eq
#print axioms window
end
end GrowthLens
