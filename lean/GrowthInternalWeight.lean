import GrowthInternalMixed

/-! Any subset of the batches may be selected. Their weights are controlled
by their own phase-kernel ranks and the total squared error on the subset. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open GrowthRoute.Mixed (Label Phase main kernel)
open GrowthRoute.Digits (radix)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {β : Type}

private theorem root_sum (S : Finset β) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (x y : β → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, A * (x i)^2 ≤ B * (y i)^2) :
    A * (∑ i ∈ S, x i)^2 ≤ B * (∑ i ∈ S, y i)^2 := by
  have he (i) : Real.sqrt A * x i ≤ Real.sqrt B * y i := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hy i))
    rw [mul_pow,mul_pow,Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact h i
  have hh := sum_le_sum (s := S) (fun i _ => he i)
  rw [← mul_sum, ← mul_sum] at hh
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
    (sum_nonneg fun i _ => hx i)) hh 2
  rwa [mul_pow,mul_pow,Real.sq_sqrt ha, Real.sq_sqrt hb] at hs

private theorem err_cs {σ : Type} [Fintype σ] (S : Finset β) (r : β → ℝ)
    (hr : ∀ i, 0 ≤ r i) (e : β → σ → ℝ) :
    (∑ i ∈ S, Real.sqrt (r i) * ∑ h, e i h)^2 ≤
      ((Fintype.card σ : ℝ) * ∑ i ∈ S, r i) * ∑ i ∈ S, ∑ h, (e i h)^2 := by
  have hs := sum_mul_sq_le_sq_mul_sq (S ×ˢ univ)
    (fun p : β × σ => Real.sqrt (r p.1)) (fun p => e p.1 p.2)
  simpa only [sum_product,Real.sq_sqrt (hr _),sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    using hs

private theorem aggregate {σ : Type} [Fintype σ] (S : Finset β) (A B D : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (x r G : β → ℝ) (e : β → σ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, 0 ≤ G i) (he : ∀ i h, 0 ≤ e i h)
    (hw : ∀ i, A * (x i)^2 ≤ B * r i * (G i + Real.sqrt D * ∑ h, e i h)^2) :
    A * (∑ i ∈ S, x i)^2 ≤ B * ((∑ i ∈ S, Real.sqrt (r i) * G i) +
      Real.sqrt (D * Fintype.card σ * (∑ i ∈ S, r i) * ∑ i ∈ S, ∑ h, (e i h)^2))^2 := by
  let y (i : β) := Real.sqrt (r i) * (G i + Real.sqrt D * ∑ h, e i h)
  have hy (i) : 0 ≤ y i := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hg i)
    (mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun h _ => he i h)))
  have h (i) : A * (x i)^2 ≤ B * (y i)^2 := by
    rw [show (y i)^2 = r i * (G i + Real.sqrt D * ∑ h, e i h)^2 by
      unfold y; rw [mul_pow,Real.sq_sqrt (hr i)],← mul_assoc]
    exact hw i
  refine (root_sum S A B ha hb x y hx hy h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun i _ => hy i) ?_ 2) hb)
  have hy' : ∑ i ∈ S, y i = (∑ i ∈ S, Real.sqrt (r i)*G i) +
      Real.sqrt D * ∑ i ∈ S, Real.sqrt (r i) * ∑ h, e i h := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold y
    ring
  rw [hy']
  refine add_le_add_right ?_ _
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hd]
  refine (mul_le_mul_of_nonneg_left (err_cs S r hr e) hd).trans ?_
  exact le_of_eq (by ring)

variable {q d b : ℕ} [NeZero d] [NeZero b]
  {τ ρ I J K : Type} [Fintype τ] [Fintype ρ] [Fintype I] [Fintype J] [Fintype K]

def rankAt (d : ℕ) [NeZero d] (z : β → τ → Phase q) (g : β → τ → ℂ) (i : β) : ℝ :=
  (kernel d (z i) (g i)).rank

def weight (g : β → τ → ℂ) (S : Finset β) : ℝ := ∑ i ∈ S, ‖∑ t, g i t‖

def errSq (z : β → τ → Phase q) (s g : β → τ → ℂ)
    (w : β → ρ → Output q b I J K) (S : Finset β) : ℝ :=
  ∑ i ∈ S, ∑ h, ‖residual (z i) (s i) (g i) (w i) h‖^2

omit [NeZero b] in
theorem card_labels : (Fintype.card (Label q b) : ℝ) = (4*(b:ℝ))^(q+5) := by
  simp [Label,Direct.W,show q+1+4 = q+5 by omega]

/-- The selected weight is a sum of absolute values. Other batches
cannot mask its contribution, even when they have large rank. -/
theorem weighted (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b I J K) (S : Finset β) :
    (d:ℝ)^(5*q) * (volume I J K)^2 * (weight g S)^2 ≤
      ((q:ℝ)+1)*((∑ i ∈ S, Real.sqrt (rankAt d z g i) * growth (w i)) +
        Real.sqrt ((d:ℝ)^q * volume I J K * (4*(b:ℝ))^(q+5) *
          (∑ i ∈ S, rankAt d z g i) * errSq z s g w S))^2 := by
  have h := aggregate S ((d:ℝ)^(5*q) * (volume I J K)^2) ((q:ℝ)+1) ((d:ℝ)^q * volume I J K)
    (by positivity) (by positivity) (by unfold volume; positivity)
    (fun i => ‖∑ t, g i t‖) (rankAt d z g) (fun i => growth (w i))
    (fun i h => ‖residual (z i) (s i) (g i) (w i) h‖)
    (fun _ => norm_nonneg _) (fun _ => by unfold rankAt; positivity)
    (fun _ => sum_nonneg fun _ _ => by unfold mass; positivity) (fun _ _ => norm_nonneg _)
    (fun i => one_rank hb _ (hz i) (s i) _ _)
  rw [card_labels] at h
  exact h

#print axioms weighted
end
end GrowthInternal
