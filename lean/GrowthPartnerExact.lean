import GrowthPartnerStrong

/-! A rank-sensitive obstruction from the opposite diagonal restrictions. -/
namespace GrowthPartner
open Matrix GrowthFrame GrowthExact GrowthVolume GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {J I τ : Type} [Fintype J] [DecidableEq J]
local notation "q" => (Fintype.card J : ℝ)
local notation "V" => Matrix J Unit 𝕜
local notation "M" => Matrix J J 𝕜

variable [Fintype I] [DecidableEq I] [Fintype τ] [DecidableEq τ]
  (A B O : τ → Matrix I I 𝕜)
local notation "n" => (Fintype.card I : ℝ)
local notation "R" => (Fintype.card τ : ℝ)
local notation "C" => (fun t => (O t)ᵀ)
local notation "g" => (fun t => growth (A t) (B t) (O t))
local notation "Γ" => (∑ t, g t)
local notation "L" => Fin (width n)
local notation "W" => Matrix L (I × I) 𝕜
local notation "d₀" => height n R

def Demands (p b : ℝ) : Prop :=
  ∃ S : Finset τ, S.card = width n ∧ ∃ X Y Z : W,
    Bound 1024 X ∧ Bound 1024 Y ∧ Bound 1024 Z ∧
    ‖(X ⊗ₖ (Y ⊗ₖ Z))*block A B C S - (d₀:𝕜) • diagVec L 𝕜‖^2 ≤
      3 * (d₀^2 * width n/1024) ∧
    ‖(X ⊗ₖ (Y ⊗ₖ Z))*block A B C Sᶜ + (d₀:𝕜) • diagVec L 𝕜‖^2 ≤
      7 * (d₀^2 * width n/1024) ∧
    Test (readout X A) (pair Y Z B C) Sᶜ d₀ ∧
    ∃ m : ℕ, 3*(width n:ℝ) ≤ 4*m ∧
      Strong X Y Z A B C Sᶜ (fun t => p+b/g t) m

omit [DecidableEq τ] in
theorem budget {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (s : Finset τ) :
    (∑ t ∈ s, min d₀ (2048*(p+b/g t)*growth (A t) (B t) (C t))) ≤ 2048*(p*Γ+b*R) := by
  apply le_trans (b := ∑ t ∈ s, 2048*(p*g t+b))
  · apply sum_le_sum
    intro t _
    apply (min_le_right _ _).trans
    have hu : b/g t*g t ≤ b := by
      by_cases he : g t = 0
      · simpa only [he,div_zero,mul_zero] using hb
      exact (div_mul_cancel₀ _ he).le
    simp only [growth,frobenius_norm_transpose] at hu ⊢
    linarith
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun t _ _ => by unfold growth; positivity)).trans_eq
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm R]

theorem algorithm (h : GrowthAlgorithm.Computes A B O) (hn : 0 < n)
    (hu : 64*1024^4*R^2 ≤ n^5)
    {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hc : 262144*R*(p*Γ+b*R) ≤ n^5) :
    Demands A B O p b := by
  have he := GrowthAlgorithm.coefficients _ _ _ h
  have hr := GrowthFold.count A B C (fun _ => 1)
    (fun _ => zero_le_one) (by simpa using he) hn
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hd : 0 < d₀ := by unfold height; positivity
  obtain ⟨S,hS,X,Y,Z,hX,hY,hZ,h₁,h₂⟩ :=
    relative _ _ _ h (by norm_num : (0:ℝ) < 1024) hn hu
  refine ⟨S,hS,X,Y,Z,hX,hY,hZ,h₁,h₂,partner X Y Z A B C Sᶜ hd.le (by norm_num : (448:ℝ) ≤ 1024)
    (by simpa only [Fintype.card_fin] using h₂),?_⟩
  obtain ⟨m,hm,hl⟩ := strong X Y Z A B C (s:=Sᶜ) hd.le hX hY hZ
    (by simpa only [Fintype.card_fin] using h₂) (fun t => p+b/g t) (fun t => by unfold growth; positivity)
  rw [Fintype.card_fin] at hl
  refine ⟨m,?_,hm⟩
  have hw : n^2 ≤ 8*(width n:ℝ) := by
    unfold width
    push_cast
    linarith only [Nat.lt_floor_add_one (n^2/8)]
  have he' : 2048*(p*Γ+b*R) ≤ d₀*width n/8 := by
    unfold height
    field_simp
    linarith only [hc,mul_le_mul_of_nonneg_left hw (show 0 ≤ n^3 by positivity)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hl,(budget A B O hp hb Sᶜ).trans he']

#print axioms algorithm

end
end GrowthPartner
