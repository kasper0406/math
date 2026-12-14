import GrowthTripleQuadratic

/-! Scale down a stronger product allowance to get the optimal
uniform large-error regime. -/
namespace GrowthTriple
open Matrix GrowthFraction Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ) (X Y Z : Matrix (ι × ι) (ι × ι) ℂ)
local notation "g" => (fun t => growth (A t) (B t) (C t))

theorem large (hn : 0 < n) {ε c : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hbranch : 2*(c-1) ≤ c*ε)
    (he : ∑ p, ‖residual A B C p‖^2 ≤ n^3 * ε^2) :
    ∃ p : τ → ℝ, c*(1-ε) ≤ (∑ t, p t) ∧ (∑ t, p t) ≤ 1 ∧
      (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ c*g t) ∧
      ∀ S : Finset τ, n^2 * (∑ i ∈ S, p i) ≤ dim (flat A) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat B) S ∧
        n^2 * (∑ i ∈ S, p i) ≤ dim (flat C) S := by
  rcases hε.eq_or_lt with h|h
  · subst ε
    have hc' : c ≤ 1 := by linarith
    obtain ⟨p,hp,hu,ht,hs⟩ := robust A B C hn (le_refl 0) he
    refine ⟨fun t => c*p t,?_,?_,?_,?_⟩
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hp hc
    · rw [← mul_sum]
      exact (mul_le_of_le_one_left (sum_nonneg fun t _ => (ht t).1) hc').trans
        hu
    · intro t
      rw [mul_left_comm]
      exact ⟨mul_nonneg hc (ht t).1,mul_le_mul_of_nonneg_left (ht t).2 hc⟩
    · intro S
      rw [← mul_sum]
      have h' := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sum_nonneg (s:=S) fun t _ => (ht t).1) hc') (sq_nonneg n)
      exact ⟨h'.trans (hs S).1,h'.trans (hs S).2.1,h'.trans (hs S).2.2⟩
  let d := 2/(2-ε)
  have he' : 0 < 2-ε := by linarith
  have hd : 1 < d := (lt_div_iff₀ he').mpr (by linarith)
  have hd' : 0 < d := zero_lt_one.trans hd
  have hcd : c/d ≤ 1 := (div_le_iff₀ hd').mpr (by
    rw [one_mul]
    exact (le_div_iff₀ he').mpr (by linarith))
  have h0 := div_nonneg hc hd'.le
  obtain ⟨p,hp,hu,ht,hs⟩ := tuned A B C hn hd he
  refine ⟨fun t => c/d*p t,?_,?_,?_,?_⟩
  · rw [← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left hp h0)
    have h1 : d-1 = ε/(2-ε) := by unfold d; field_simp; ring
    rw [rate,h1]
    unfold d
    apply le_of_eq
    field_simp
    ring
  · rw [← mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun t _ => (ht t).1) hcd).trans hu
  · intro t
    rw [mul_left_comm]
    refine ⟨mul_nonneg h0 (ht t).1,(mul_le_mul_of_nonneg_left (ht t).2 h0).trans_eq ?_⟩
    rw [← mul_assoc,div_mul_cancel₀ _ hd'.ne']
  · intro S
    rw [← mul_sum]
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sum_nonneg (s:=S) fun t _ => (ht t).1) hcd) (sq_nonneg n)
    exact ⟨h'.trans (hs S).1,h'.trans (hs S).2.1,h'.trans (hs S).2.2⟩

#print axioms large
end
end GrowthTriple
