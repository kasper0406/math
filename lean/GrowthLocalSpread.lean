import GrowthLocalTail

/-! A choice of the smaller residual one-norm on each term.
The sum of its squares is charged against the squared growth. -/
namespace GrowthLocal
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "n" => (Fintype.card ι : ℝ)

theorem split_charge {α : Type*} [Fintype α] (u v : α → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∑ x, v x ^ 2 ≤ 1) (g : ℝ) (hg : 0 ≤ g) :
    ∃ c q : α → ℝ, (∀ x, 0 ≤ c x ∧ 0 ≤ q x ∧ g * u x * v x ≤ c x * q x) ∧
      ∑ x, c x ≤ g ∧ ∑ x, q x ^ 2 ≤ (∑ x, u x)^2 := by
  let p := ∑ x, u x
  have hp : 0 ≤ p := sum_nonneg fun x _ => hu x
  refine ⟨fun x => g * u x / p, fun x => p * v x,?_,?_,?_⟩
  · intro x
    refine ⟨div_nonneg (mul_nonneg hg (hu x)) hp,mul_nonneg hp (hv x),?_⟩
    rcases hp.eq_or_lt with h|h
    · have h0 : u x ≤ p := single_le_sum (f:=u) (fun y _ => hu y) (mem_univ x)
      rw [show u x = 0 from le_antisymm (h0.trans h.ge) (hu x)]
      simp [← h]
    rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
  · rw [← sum_div,← mul_sum]
    change g*p/p ≤ g
    rcases hp.eq_or_lt with h|h
    · simpa only [← h,mul_zero,zero_div] using hg
    rw [mul_div_cancel_right₀ _ h.ne']
  · simp only [mul_pow,← mul_sum]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg p)).trans (mul_one _).le


variable (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "γ" => (∑ t, weights A B C t)

variable (S : τ → Finset (ι × ι))

def spread (t : τ) := min (∑ x, free A S t x) (∑ x, loadAt B C S t x)

omit [Fintype τ] in
theorem choose_charge (t : τ) :
    ∃ c q : ι × ι → ℝ, (∀ x, 0 ≤ c x ∧ 0 ≤ q x ∧ rest A B C S t x ≤ c x * q x) ∧
      ∑ x, c x ≤ weights A B C t ∧ ∑ x, q x ^ 2 ≤ spread A B C S t ^ 2 := by
  have hu (x) : 0 ≤ free A S t x := by unfold free entry; split <;> positivity
  have hv (x) : 0 ≤ loadAt B C S t x := by unfold loadAt across; split <;> positivity
  unfold spread
  rcases le_total (∑ x, free A S t x) (∑ x, loadAt B C S t x) with h|h
  · rw [min_eq_left h]
    obtain ⟨c,q,hq,hl,hr⟩ := split_charge _ _ hu hv (energy_load B C S t) _
      (weights_nonneg A B C t)
    exact ⟨c,q,fun x => ⟨(hq x).1,(hq x).2.1,((basic A B C S t x).2.2).trans
      (hq x).2.2⟩,hl,hr⟩
  · rw [min_eq_right h]
    obtain ⟨c,q,hq,hl,hr⟩ := split_charge _ _ hv hu (energy_free A S t) _
      (weights_nonneg A B C t)
    refine ⟨c,q,fun x => ⟨(hq x).1,(hq x).2.1,((basic A B C S t x).2.2).trans ?_⟩,hl,hr⟩
    rw [mul_right_comm]
    exact (hq x).2.2

include hid in
theorem masked :
    (n^3 - (∑ t, (S t).card : ℝ))^3 ≤ γ^2 * ∑ t, spread A B C S t ^ 2 := by
  choose c q hc hl hr using choose_charge A B C S
  have h := GrowthGadget.aggregate (fun p : τ × ι × ι => q p.1 p.2)
    (fun p => c p.1 p.2) (fun p => rest A B C S p.1 p.2) (fun p => (hc _ _).2.1)
    (fun p => (hc _ _).1) (fun p => (basic A B C S _ _).1)
    (fun p => (basic A B C S _ _).2.1) (fun p => (hc _ _).2.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁:=τ), Fintype.sum_prod_type (α₁:=τ)] at h
  refine le_trans ((Odd.pow_le_pow (by decide : Odd 3)).mpr (residual A B C hid S)) (h.trans ?_)
  exact mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun t _ => sum_nonneg fun x _ =>
    (hc t x).1) (sum_le_sum fun t _ => hl t) 2) (sum_le_sum fun t _ => hr t)
    (by positivity) (sq_nonneg _)

#print axioms masked

end
end GrowthLocal
